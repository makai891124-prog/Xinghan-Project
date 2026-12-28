import FourteenRepaintIndependent

/-! 固定第一位的所有适当着色都由相对选择描述。没有改变外圈的情形得到同样的充要关系。 -/

namespace Xinghan.Joint.Repaint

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
open Xinghan.Joint.SignField (report)
variable {μ h k₁ : V → Bool} {F R J : V → V → Prop} {g g₁ : V → Color}
  {p : V → Int} {A B : V → Prop} {C : (V → Prop) → (V → Prop) → Prop}
open Xinghan.Joint.Relative

def delta (g g₁ : V → Color) (x : V) := decide (second g x ≠ second g₁ x)

theorem restore (t : first g = first g₁) : paint g (delta g g₁) = g₁ := by
  funext x
  apply Prod.ext
  · exact congrFun t x
  change change (delta g g₁ x) (second g x) = second g₁ x
  unfold delta change
  split
  · rename_i l
    have u : second g x ≠ second g₁ x := by simpa using l
    exact (Bool.eq_not_of_ne u.symm).symm
  rename_i l
  simpa using l

theorem steady (a : Proper G.edge g) (e : G.edge x y) (t : first g x = first g y) :
    second g y = !second g x :=
  Bool.eq_not_of_ne fun l => a _ _ e (Prod.ext t l.symm)

theorem complete (a : Proper G.edge g) (b : Proper G.edge g₁) (t : first g = first g₁) :
    realizes G (first g) (chosen G g (unequal (delta g g₁))) (delta g g₁) := by
  let F (x y : V) := delta g g₁ x ≠ delta g g₁ y
  have d : realizes G (first g) F (delta g g₁) := by
    refine ⟨?_,fun _ _ _ => Iff.rfl⟩
    intro i j e u
    have l := steady a e u
    rw [t] at u
    have r := steady b e u
    simp [delta,l,r]
  exact ⟨d.1,fun _ _ e => (factor d e).symm⟩

theorem exhaust (m : sheet G v Y fs) (a : Proper (cut G v).edge g)
    (b : Proper (cut G v).edge g₁) (t : first g = first g₁)
    (same : ∀ i, g₁ (Y i) = g (Y i)) :
    ∃ C h, quiet (cut G v) Y g C ∧ realizes (cut G v) (first g) (chosen (cut G v) g C) h ∧
      paint g h = g₁ := by
  have u (i : Seat) : delta g g₁ (Y i) = false := by simp [delta,second,same]
  have k := complete a b t
  exact ⟨_,_,(pin m.wheel k (u .p)).mpr u,k,restore t⟩

end Xinghan.Joint.Repaint
