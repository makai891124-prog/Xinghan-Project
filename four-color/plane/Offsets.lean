import FourCorners

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {R I : Type} {p q r : I → Digit} {a b : Digit}


/-- A normalized additional reading vanishes on both axis types.
    Its ratio to the first coordinate is constant on each corner type. -/
def Offsets (p q r w : I → Digit) (k : Digit → Digit → Digit) : Prop :=
  ∀ i, w i = k (p i * q i) (p i * r i) * p i

def Differs (k : Digit → Digit → Digit) : Prop :=
  ¬ (k 1 1 = k 1 (-1) ∧ k 1 1 = k (-1) 1 ∧ k 1 1 = k (-1) (-1))

lemma plus_or_minus : ∀ x : Digit, x ≠ 0 → x = 1 ∨ x = -1 := by decide

lemma cover_square {k : Digit → Digit → Digit} (h : Differs k) :
    ∃ x y z : Digit, y ≠ 0 ∧ z ≠ 0 ∧
      ∀ t u : Digit, t ≠ 0 → u ≠ 0 → x+y*t+z*u+k t u ≠ 0 := by
  obtain ⟨x,y,z,hy,hz,h1,h2,h3,h4⟩ :=
    square_exit (k 1 1) (k 1 (-1)) (k (-1) 1) (k (-1) (-1)) h
  refine ⟨x,y,z,hy,hz,?_⟩
  intro t u ht hu
  rcases plus_or_minus _ ht with rfl|rfl <;> rcases plus_or_minus _ hu with rfl|rfl
  · simpa only [mul_one] using h1
  · simpa only [mul_one,mul_neg,sub_eq_add_neg] using h2
  · simpa only [mul_one,mul_neg,sub_eq_add_neg] using h3
  · simpa only [mul_one,mul_neg,sub_eq_add_neg] using h4

lemma axes_ok : ∀ x y z w : Digit, x*x+y*y = 1 → z ≠ 0 → w ≠ 0 →
    z*x+w*y ≠ 0 := by
  intro x y z w h hz hw
  have h1 : (x = 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ y = 0) :=
    (show ∀ x y : Digit, x*x+y*y = 1 →
      (x = 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ y = 0) by decide) _ _ h
  rcases h1 with ⟨rfl,t⟩|⟨t,rfl⟩
  · rw [mul_zero,zero_add]
    exact units _ _ hw t
  · rw [mul_zero,add_zero]
    exact units _ _ hz t

theorem offset_exit {w : I → Digit} (h : SignedFrame p q r)
    {k : Digit → Digit → Digit} (hoff : Offsets p q r w k) (hk : Differs k) :
    ∃ x y z, Live (sheet p q r x y z + w) := by
  obtain ⟨x,y,z,hy,hz,hc⟩ := cover_square hk
  refine ⟨x,y,z,?_⟩
  intro i
  rw [Pi.add_apply,sheet,hoff]
  by_cases hp : p i = 0
  · rw [hp,mul_zero,zero_add,mul_zero,add_zero]
    have hi : -(p i*p i)+q i*q i+r i*r i = 1 := h i
    rw [hp,mul_zero,neg_zero,zero_add] at hi
    exact axes_ok _ _ _ _ hi hy hz
  · have hq : q i ≠ 0 := fun e => hp (axis_left h e)
    have hr : r i ≠ 0 := fun e => hp (axis_right h e)
    have he := units _ _ (hc _ _ (units _ _ hp hq) (units _ _ hp hr)) hp
    rw [add_mul,add_mul,add_mul,mul_assoc y,mul_assoc z,mul_comm (p i * q i),
      mul_comm (p i * r i),sign_inverse _ _ hp,sign_inverse _ _ hp] at he
    exact he

variable [Fintype I] {A : R → I → Digit} {w : I → Digit}

lemma Quiet.add {s t : I → Digit} (hs : Quiet A s) (ht : Quiet A t) : Quiet A (s+t) := by
  intro j
  rw [dot_add_right,hs j,ht j,add_zero]

/-- On a signed frame, any new balanced mode with coherent and
    nonconstant normalized offsets breaks the six-type obstruction. -/
theorem fourth_exit (hp : Quiet A p) (hq : Quiet A q) (hr : Quiet A r) (hw : Quiet A w)
    (h : SignedFrame p q r) {k : Digit → Digit → Digit} (hoff : Offsets p q r w k)
    (hk : Differs k) : ∃ v, Quiet A v ∧ Live v := by
  obtain ⟨x,y,z,hv⟩ := offset_exit h hoff hk
  exact ⟨_, (hp.blend hq hr x y z).add hw,hv⟩

end Xinghan.Plane
