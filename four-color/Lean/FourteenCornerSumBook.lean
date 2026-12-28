import FourteenDiskDualResult

/-! 每条实边两种方向都记一次。没有相应三角形的方向必须读零。 -/

namespace Xinghan.Joint.CornerSum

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

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum

open AdjacencySum (simple link)
variable {r : V → Bool} {f₀ g₀ : V → Int}

open KernelMatrix (A)
open AdjacencySum (presents)
open StripFlow (sheet)
open Xinghan.Joint.Forms (constantOn dot probe)
open Xinghan.Joint.BinaryRows (works)
variable {P T : V → V → Int} {L : (V → V → Int) → Int} {J : Seat → V}

open DiskDual (diff)
variable {I R : Type} {z₀ : R} {F : V → V → R} {u₀ : V → I → Bool}
  {B C : V → R → Int} {g h : (I → Bool) → Int}


def both (E : List (Edge V)) := E ++ E.map Prod.swap

theorem unique (d : simple E) : (both E).Nodup := by
  refine List.nodup_append.mpr ⟨d.1,?_,?_⟩
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp ?_ d.1
    exact fun h e => h (by simpa using congrArg Prod.swap e)
  rintro ⟨x,y⟩ m v n e
  obtain ⟨⟨a,b⟩,k,rfl⟩ := List.mem_map.mp n
  simp only [Prod.swap,Prod.mk.injEq] at e
  exact d.2 x y m (by rw [e.1,e.2]; exact k)

theorem extends_edges (w : Completion.scene G s v Y fs) (j : presents (cut G v) E) :
    fs.flatMap sides ⊆ both E := by
  rintro ⟨x,y⟩ m
  obtain ⟨z,n⟩ := Gauge.side_hit m
  have e : (cut G v).edge x y := Crease.side.edge w (.inl n)
  rcases (j x y).mpr e with h|h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨(y,x),h,rfl⟩)

theorem book (w : Completion.scene G s v Y fs) (j : presents (cut G v) E) (d : simple E)
    (off : ∀ x y, (x,y) ∉ fs.flatMap sides → W x y = 0) :
    total E (fun x y => W x y + W y x) = total (fs.flatMap sides) W := by
  have h : total (both E) W = total (fs.flatMap sides) W :=
    FaceParity.restrict_sum (SmallControl.sides_once w.wheel w.shortest)
      (unique d) (extends_edges w j) fun ⟨x,y⟩ _ => off x y
  rwa [both,total_append,Area.reversed,← total_add] at h

theorem telescopes (u : ts ⊆ fs)
    (h : ∀ x y z, CyclicFace fs x y z → W x y + W y z + W z x = 0) :
    total (ts.flatMap sides) W = 0 := by
  induction ts with
  | nil => rfl
  | cons f ts ih =>
    obtain ⟨x,y,z⟩ := f
    have k := h x y z (.inl (u List.mem_cons_self))
    rw [List.flatMap_cons,total_append,ih (fun _ m => u (List.mem_cons_of_mem _ m))]
    simp only [sides,total,List.map_nil,List.sum_nil,List.map_cons,List.sum_cons]
    omega

end Xinghan.Joint.CornerSum
