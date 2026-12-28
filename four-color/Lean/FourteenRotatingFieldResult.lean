import FourteenRotatingFieldComplete

/-! 中点在任何容纳两端的同一闭象限里。L 形凹口显示再多方向也不能替代原分簇。 -/

namespace Xinghan.Joint.RotatingField

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open DoubleControl (permit recover kept observe)
variable {X F I R : Type} {A B : X → Prop} {S : V → X → Prop}
  {p q : X} {f : V → Color} {H : F → X → R × R} {t₀ : R}

variable [LE R] {j : F} {a b : R}

variable {J : F → X → Int × Int} {z₀ : X}

def middle (J : F → X → Int × Int) (p q z₀ : X) :=
  ∀ f, 2 * (J f z₀).1 = (J f p).1 + (J f q).1 ∧
    2 * (J f z₀).2 = (J f p).2 + (J f q).2

theorem interval (c : Bool) {a x y z : Int} (h : half c a x) (k : half c a y)
    (m : 2*z = x+y) : half c a z := by
  cases c <;> simp [half] at h k ⊢ <;> omega

theorem forced (j : middle J p q z₀) (b : A p) (c : A q) (α : Color) :
    recover (sheet J α) A z₀ := by
  intro f a
  have h := a _ b
  have k := a _ c
  exact ⟨interval _ h.1 k.1 (j f.1).1,interval _ h.2 k.2 (j f.1).2⟩

def elbow (p : Int × Int) :=
  0 ≤ p.1 ∧ p.1 ≤ 6 ∧ 0 ≤ p.2 ∧ p.2 ≤ 6 ∧ (p.1 ≤ 2 ∨ p.2 ≤ 2)

def axes (v p : Int × Int) : Int × Int := OriginPlane.pull v p

theorem gap (α : Color) :
    ¬elbow (3,3) ∧ recover (sheet axes α) elbow (3,3) := by
  refine ⟨by unfold elbow; decide,forced (p := (0,6)) (q := (6,0)) ?_ (by unfold elbow; decide) (by unfold elbow; decide) _⟩
  intro f
  simp only [axes,OriginPlane.pull]
  constructor <;> grind only

theorem loss (α : Color) :
    permit (sheet axes α) elbow = permit (sheet axes α)
      (fun p => elbow p ∨ p = (3,3)) := by
  funext f
  apply propext
  constructor
  · intro e p u
    rcases u with h|rfl
    · exact e p h
    exact (gap α).2 f e
  exact fun e p t => e p (.inl t)

end Xinghan.Joint.RotatingField
