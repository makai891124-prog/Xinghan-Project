import FourteenOddFlowPair

/-! 以任意内点集测试。奇度点数的奇偶等于穿出这个点集的非零流的奇偶。 -/

namespace Xinghan.Joint.OddFlow

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
open Xinghan.Joint.StripFlow (sheet)
variable {μ h h₁ : V → Bool} {A : V → Prop} {r : List (Face V)} {f : Face V}
open Xinghan.Joint.BinaryRows
open Xinghan.Joint.Relative (one realizes localRule)
open Xinghan.Joint.Repaint (first second)
variable {g : V → Color}
open Xinghan.Joint.FaceParity
open Xinghan.Joint.Relative (zone shared)
open Xinghan.Euler (neighbors mem_neighbors neighbors_nodup)
open Xinghan.Joint.ClusterParity
open Xinghan.Joint.OneSeat (binaryGoal single)
variable {ν η : V → Bool}

abbrev insideList (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V)) :=
  (fs.flatMap sides).Perm (border Y ++ D ++ D.map Prod.swap)

theorem sidesOf (u : insideList Y fs D) (i : (x,y) ∈ D) :
    (∃ z, CyclicFace fs x y z) ∧ (∃ w, CyclicFace fs y x w) := by
  exact ⟨side_hit (u.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ i))),
    side_hit (u.mem_iff.mpr (List.mem_append_right _ (List.mem_map_of_mem (f := Prod.swap) i)))⟩

theorem edgeOf (m : sheet G v Y fs) (u : insideList Y fs D) (i : (x,y) ∈ D) :
    (cut G v).edge x y := by
  obtain ⟨z,t⟩ := (sidesOf u i).1
  exact (tri_edges m.shortest.1.1 t).1

theorem response (m : sheet G v Y fs) (a : Proper (cut G v).edge g)
    (u : insideList Y fs D) (r : ∀ i, h (Y i) = false) :
    countAt fs h % 2 = total D (payment (current fs g) h) % 2 := by
  have zero : total (border Y) (corner fs g h) = 0 := by
    simp [border,total,corner,r,one]
  rw [even_total m a r,Surgery.perm_total u,total_append,total_append,zero,Int.zero_add,
    Area.reversed,paired]

theorem odd_boundary (m : sheet G v Y fs) (a : Proper (cut G v).edge g)
    (b : Supports (cut G v) s) (u : insideList Y fs D) (r : ∀ i, h (Y i) = false) :
    (oddCount s (degree (cut G v) s) h : Int) % 2 =
    total D (payment (current fs g) h) % 2 := by
  rw [← response m a u r,census m b r,residue]

theorem value (m : sheet G v Y fs) (t : CyclicFace fs x y z) (f : CyclicFace fs y x w) :
    current fs g x y =
      if first g x = first g y then one (second g z) - one (second g w) else 0 := by
  rw [current,at_face m t,at_face m f]
  grind only

theorem live (m : sheet G v Y fs) (a : Proper (cut G v).edge g)
    (t : CyclicFace fs x y z) (f : CyclicFace fs y x w) :
    current fs g x y ≠ 0 ↔ first g x = first g y ∧ g z ≠ g w := by
  rw [value m t f]
  by_cases k : first g x = first g y
  · have p := not_flat a m.shortest.1.1 _ _ _ t
    have q := not_flat a m.shortest.1.1 _ _ _ f
    have i : first g z = first g w := by
      apply @bit_unique (first g x) (first g z) (first g w)
      all_goals unfold mixed at *; grind only
    have j : g z = g w ↔ second g z = second g w :=
      ⟨fun l => congrArg Prod.snd l, fun l => Prod.ext i l⟩
    simp only [ne_eq,j,ite_eq_left k]
    cases second g z <;> cases second g w <;> simp [one,k]
  simp [k]

end Xinghan.Joint.OddFlow
