import FourteenFixedQuadrantResult

/-! 任选一架方向，把原点投影移到整块图形的两个外侧界限。极小值和极大值不必由同一个点取得。 -/

namespace Xinghan.Joint.RotatingField

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open DoubleControl (permit recover kept observe)
variable {X F I R : Type} {A B : X → Prop} {S : V → X → Prop}
  {p q : X} {f : V → Color} {H : F → X → R × R} {t₀ : R}

variable [LE R] {j : F} {a b : R}

abbrev Frame (F R : Type) := F × R × R

def half (sign : Bool) (a x : R) := if sign then a ≤ x else x ≤ a

def sheet (H : F → X → R × R) (α : Color) (u : Frame F R) (x : X) :=
  half α.1 u.2.1 (H u.1 x).1 ∧ half α.2 u.2.2 (H u.1 x).2

def bounded (H : F → X → R × R) (A : X → Prop) :=
  ∀ j, ∃ a b c d, ∀ x, A x →
    a ≤ (H j x).1 ∧ (H j x).1 ≤ b ∧ c ≤ (H j x).2 ∧ (H j x).2 ≤ d

theorem one (u : bounded H A) (α : Color) (j : F) :
    ∃ a b, permit (sheet H α) A (j,a,b) := by
  obtain ⟨a,b,c,d,k⟩ := u j
  refine ⟨if α.1 then a else b,if α.2 then c else d,?_⟩
  intro x h
  obtain ⟨r,t,v,w⟩ := k x h
  unfold sheet half
  cases e : α.1 <;> cases o : α.2 <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;>
    exact ⟨by assumption,by assumption⟩

theorem always (u : bounded H A) (α : Color) (θ : I → F) :
    ∃ φ : I → Frame F R, ∀ i, (φ i).1 = θ i ∧ permit (sheet H α) A (φ i) := by
  have p (i) : ∃ o : Frame F R, o.1 = θ i ∧ permit (sheet H α) A o := by
    obtain ⟨a,b,t⟩ := one u α (θ i)
    exact ⟨(_,a,b),rfl,t⟩
  exact ⟨fun i => Classical.choose (p i),fun i => Classical.choose_spec (p i)⟩

theorem all_shapes (u : ∀ x, bounded H (S x)) (f : V → Color) (θ : I → V → F) :
    ∃ φ : I → V → Frame F R, ∀ i x,
      (φ i x).1 = θ i x ∧ permit (sheet H (f x)) (S x) (φ i x) := by
  have t (x) := always (u x) (f x) (fun i => θ i x)
  exact ⟨fun i x => Classical.choose (t x) i,fun i x => Classical.choose_spec (t x) i⟩

end Xinghan.Joint.RotatingField
