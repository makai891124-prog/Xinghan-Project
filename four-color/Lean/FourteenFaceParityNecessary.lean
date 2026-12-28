import FourteenFaceParityMass

/-! 合法着色中，一簇并集每经过一张混合面，就恰好在一条跨边上改变第二位。 -/

namespace Xinghan.Joint.FaceParity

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

def mixed (μ : V → Bool) (x y z : V) := μ x ≠ μ y ∨ μ y ≠ μ z

def thin (fs : List (Face V)) (μ : V → Bool) :=
  ∀ x y z, CyclicFace fs x y z → mixed μ x y z

def even (G : Graph V) (Y : Seat → V) (fs : List (Face V)) (μ : V → Bool) :=
  ∀ h, unionOf G Y μ h → countAt fs h % 2 = 0

def signedEdge (g : V → Color) (h : V → Bool) (x y : V) :=
  if h x = h y then (0:Int) else diff (second g) x y

theorem not_flat (a : Proper G.edge g) (f : validFaces G fs) : thin fs (first g) := by
  intro x y z t
  obtain ⟨i,j,k⟩ := tri_edges f t
  apply Classical.byContradiction
  intro n
  unfold mixed at n
  have u : first g x = first g y ∧ first g y = first g z := by grind only
  have l := Repaint.steady a i u.1
  have r := Repaint.steady a j u.2
  apply a _ _ k
  apply Prod.ext (u.1.trans u.2).symm
  change second g z = second g x
  simp [r,l]

theorem opposite (a : Proper G.edge g) (r : unionOf G Y (first g) h) (f : validFaces G fs)
    (t : CyclicFace fs x y z) (u : h x ≠ h y) (v : h x ≠ h z) :
    second g y ≠ second g z := by
  obtain ⟨e,i,k⟩ := tri_edges f t
  have p : first g x ≠ first g y := fun n => u (r.1 _ _ e n)
  have q : first g x ≠ first g z := fun n => v (r.1 _ _ (G.symm k) n)
  exact fun w => a _ _ i (Prod.ext (bit_unique p q) w)

theorem local_count (a : Proper G.edge g) (r : unionOf G Y (first g) h) (f : validFaces G fs)
    (t : CyclicFace fs x y z) :
    row (diff h) (x,y,z) = 2 * row (signedEdge g h) (x,y,z) := by
  have i := opposite a r f t
  have j := opposite a r f (rotate t)
  have k := opposite a r f (rotate (rotate t))
  have u := @bit_unique (h x) (h y) (h z)
  have v := @bit_unique (second g x) (second g y) (second g z)
  rw [row_at,row_at]
  unfold signedEdge diff
  grind only

theorem actual (m : sheet G v Y fs) (a : Proper (cut G v).edge g) :
    even (cut G v) Y fs (first g) := by
  intro h r
  have b (ts : List (Face V)) (k : ts ⊆ fs) : total (ts.flatMap sides) (diff h) =
      2 * total (ts.flatMap sides) (signedEdge g h) := by
    induction ts with
    | nil => rfl
    | cons f ts ih =>
      obtain ⟨x,y,z⟩ := f
      have j := ih (fun _ v => k (List.mem_cons_of_mem _ v))
      have q := local_count a r m.shortest.1.1 (show CyclicFace fs x y z from .inl (k List.mem_cons_self))
      unfold row at q
      rw [List.flatMap_cons,total_append,total_append]
      omega
  have d := b _ (List.Subset.refl _)
  have i : ∀ x y, signedEdge g h x y = signedEdge g h y x := by
    intro x y
    unfold signedEdge diff
    grind only
  have l := even_sum m.shortest.1 i (fun j => by simp [signedEdge,r.2])
  have t := mass m r.2
  omega

end Xinghan.Joint.FaceParity
