import FourteenRelativeZone

/-! 反方向。可实现的方案一定只取决于两簇的身份。再给出相对选择不变时剩下的常数自由。 -/

namespace Xinghan.Joint.Relative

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

def unequal (h : V → Bool) (A B : V → Prop) :=
  ∃ i j, A i ∧ B j ∧ h i ≠ h j

theorem recover (a : realizes G μ F h) :
    unequal h (zone G μ x) (zone G μ y) ↔ h x ≠ h y := by
  constructor
  · rintro ⟨i,j,k,t,w⟩
    rw [same a k,same a t]
    exact w
  exact fun t => ⟨x,y,refl _ _ _,refl _ _ _,t⟩

theorem factor (a : realizes G μ F h) (e : G.edge x y) :
    F x y ↔ prescribe G μ (unequal h) x y := by
  rw [a.2 _ _ e]
  unfold prescribe
  split
  · rw [recover a,ne_comm (a := h y)]
    exact ⟨fun t => ⟨fun l => t (a.1 _ _ e l),t⟩,And.right⟩
  rw [recover a]
  exact ⟨fun t => ⟨fun l => t (a.1 _ _ e l),t⟩,And.right⟩

theorem all_choices (m : sheet G v Y fs) (z : V) :
    (∃ h, h z = false ∧ realizes (cut G v) μ F h) ↔
    ∃ C, ∀ i j, (cut G v).edge i j → (F i j ↔ prescribe (cut G v) μ C i j) := by
  constructor
  · rintro ⟨h,_,a⟩
    exact ⟨unequal h,fun _ _ e => factor a e⟩
  rintro ⟨C,t⟩
  obtain ⟨h,u,a,b⟩ := free m μ C z
  exact ⟨h,u,a,fun i j e => (t i j e).trans (b _ _ e)⟩

theorem agreement (a : realizes G μ F h) (b : realizes G μ F k₁)
    (t : Walk G.edge A x y) : h x = k₁ x ↔ h y = k₁ y := by
  induction t with
  | start => exact Iff.rfl
  | @step i j _ k _ ih =>
    have e := k.elim id (fun u => G.symm u)
    have r := (a.2 _ _ e).symm.trans (b.2 _ _ e)
    rw [ih]
    have l := Bool.eq_false_or_eq_true (h i)
    have p := Bool.eq_false_or_eq_true (k₁ i)
    have q := Bool.eq_false_or_eq_true (h j)
    have u := Bool.eq_false_or_eq_true (k₁ j)
    grind only

end Xinghan.Joint.Relative
