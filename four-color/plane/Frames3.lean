import Capacity

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {R I : Type} {p q r : I → Digit} {a b : Digit}


def shade (u : I → Digit) (i : I) : Digit := u i * u i

def sheet (p q r : I → Digit) (x y z : Digit) (i : I) : Digit :=
  x*p i+y*q i+z*r i

/-- Two positive squares and one negative square. Each position of
    a signed frame has exactly one of six possible projective types. -/
def SignedFrame (p q r : I → Digit) : Prop :=
  ∀ i, -shade p i + shade q i + shade r i = 1

/-- The first two types are detected by a zero in the last two
    coordinates. The other four are indexed by two nonzero digits. -/
def corner (p q r : I → Digit) (a b : Digit) (i : I) : Prop :=
  p i ≠ 0 ∧ q i = a * p i ∧ r i = b * p i

def AllSix (p q r : I → Digit) : Prop :=
  (∃ i, q i = 0) ∧ (∃ i, r i = 0) ∧
  ∀ a b : Digit, a ≠ 0 → b ≠ 0 → ∃ i, corner p q r a b i

lemma zero_alone : ∀ x y : Digit, -(x*x) + y*y = 1 → x = 0 := by decide
lemma three_same : ∀ x y z : Digit, x ≠ 0 → y ≠ 0 → z ≠ 0 →
    x+y+z = 0 → x = y ∧ y = z := by decide

lemma signed_zero (h : SignedFrame p q r) {i : I}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    sheet p q r 1 a b i = 0 ↔ corner p q r a b i := by
  have e : -(p i*p i)+q i*q i+r i*r i = 1 := h i
  rw [sheet,one_mul]
  constructor
  · intro he
    have hq : q i ≠ 0 := by
      intro eq
      rw [eq,mul_zero,add_zero] at e
      have hp := zero_alone _ _ e
      rw [hp,eq,mul_zero,add_zero,zero_add] at he
      have er := (sign_inverse b (r i) hb).symm.trans (by rw [he,mul_zero])
      rw [hp,er] at e
      exact (by decide : -((0:Digit)*0)+0*0 ≠ 1) e
    have hr : r i ≠ 0 := by
      intro er
      rw [er,mul_zero,add_zero] at e he
      have hp := zero_alone _ _ e
      rw [hp,zero_add] at he
      exact units a _ ha hq he
    have hp : p i ≠ 0 := by
      intro ep
      rw [ep] at e
      exact (show ∀ v w : Digit, v ≠ 0 → w ≠ 0 → -(0*0)+v*v+w*w ≠ 1 by decide)
        _ _ hq hr e
    obtain ⟨l,t⟩ := three_same _ _ _ hp (units _ _ ha hq) (units _ _ hb hr) he
    exact ⟨hp, (sign_inverse _ _ ha).symm.trans (congrArg (a * ·) l.symm),
      (sign_inverse _ _ hb).symm.trans (congrArg (b * ·) (l.trans t).symm)⟩
  · rintro ⟨_,hq,hr⟩
    rw [hq,hr,sign_inverse _ _ ha,sign_inverse _ _ hb]
    exact (show ∀ u : Digit, u+u+u = 0 by decide) _

lemma blend_live (p q r : I → Digit) (h : ∀ i, shade p i + shade q i + shade r i = 1) :
    Live (sheet p q r 1 1 1) := by
  intro i
  exact (show ∀ x y z : Digit, x*x+y*y+z*z = 1 → 1*x+1*y+1*z ≠ 0 by decide)
    _ _ _ (h i)

variable [Fintype I]

def Quiet (A : R → I → Digit) (u : I → Digit) : Prop := ∀ j, dot (A j) u = 0

lemma blend_dot (w p q r : I → Digit) (x y z : Digit) :
    dot w (sheet p q r x y z) = x * dot w p + y * dot w q + z * dot w r := by
  simp only [sheet,dot,mul_add,Finset.sum_add_distrib, Finset.mul_sum]
  simp only [mul_left_comm (w _)]

theorem Quiet.blend {A : R → I → Digit} (hp : Quiet A p) (hq : Quiet A q) (hr : Quiet A r)
    (x y z : Digit) : Quiet A (sheet p q r x y z) := by
  intro j
  rw [blend_dot,hp j,hq j,hr j,mul_zero,mul_zero,mul_zero,add_zero,add_zero]

end Xinghan.Plane
