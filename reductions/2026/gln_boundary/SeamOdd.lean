import SeamPentagon
import SeamPin

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)
open Classical

/-- A balanced five-word has odd multiplicity at every colour.
    Work with an arbitrary test function, so this is a single linear identity. -/
lemma bit_odd {a b c d e : D} (h : p.balanced5 a b c d e) (t : D) :
    eqBit K t a + eqBit K t b + eqBit K t c + eqBit K t d + eqBit K t e = 1 := by
  unfold balanced5 at h
  have hs : p.c a ^ 2 + p.c b ^ 2 + p.c c ^ 2 + p.c d ^ 2 + p.c e ^ 2 = 0 := by
    have sq (x y : K) : (x+y)^2 = x^2+y^2 := by rw [add_sq,p.two]; ring
    rw [← sq,← sq,← sq,← sq,h,zero_pow (by decide : 2 ≠ 0)]
  simp only [eqBit,p.twice_gate]
  linear_combination p.c t ^ 2 * h + p.c t * hs + 2 * p.two

lemma sum_five {a b c d e : D} (h : p.balanced5 a b c d e) (u : D → K) :
    u a + u b + u c + u d + u e = ∑ i, u i := by
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => congrArg (fun z => z * u i) (p.bit_odd h i))
  simpa [add_mul,Finset.sum_add_distrib,eqBit,ite_mul] using hsum

lemma disjoint_pairs {a b c d e : D} (h : p.balanced5 a b c d e) (hab : a = b) :
    c ≠ d ∧ d ≠ e ∧ c ≠ e := by
  subst b
  unfold balanced5 at h
  rw [p.twice,zero_add] at h
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    rw [p.twice,zero_add] at h
    exact p.nz _ h
  · rintro rfl
    rw [add_assoc,p.twice,add_zero] at h
    exact p.nz _ h
  · rintro rfl
    rw [add_right_comm,p.twice,zero_add] at h
    exact p.nz _ h

lemma balanced_swap (a b c d e : D) :
    p.balanced5 a b c d e ↔ p.balanced5 b a e d c := by
  unfold balanced5
  rw [show p.c a + p.c b + p.c c + p.c d + p.c e =
    p.c b + p.c a + p.c e + p.c d + p.c c by ac_rfl]

lemma diag_fix (f : D → D → K) (a b : D) :
    p.rung f a b = f b a + (if a=b then ∑ i, f i i else 0) := by
  rw [p.rung_formula]
  simp [eqBit,ite_mul]

lemma rung_if (a b : D) (f : D → D → K) (P : D → D → Prop) [DecidableRel P]
    (h : ∀ i j, p.wires a b i j → (P i j ↔ P a b)) :
    p.rung (fun i j => if P i j then f i j else 0) a b =
        if P a b then p.rung f a b else 0 := by
  unfold rung
  by_cases he : P a b
  · rw [ite_eq_left he]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    split
    next hw => exact ite_eq_left ((h i j hw).mpr he)
    next => rfl
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    split
    next hw => exact ite_eq_right (mt (h i j hw).mp he)
    next => rfl

end Palette
end Xinghan.Boundary
