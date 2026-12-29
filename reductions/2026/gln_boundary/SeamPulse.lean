import SeamOdd

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)
open Classical
variable (u : D → K)

/-! The pulse u is arbitrary, not necessarily a monomial. Keep the sum
    of its three values as a symbol through the four contractions. -/

abbrev Form5 (K : Type) := D → D → D → D → D → K

def tailWeight (a b : D) := u a + u b + ∑ x, u x

def startPulse : Form5 K := fun a b c d _ =>
  u b * (eqBit K a b + eqBit K c d + eqBit K a d)

def firstPulse : Form5 K := fun a b c d _ =>
  tailWeight u a d * eqBit K a b + u a * (eqBit K c d + eqBit K b d)

def secondPulse : Form5 K := fun a b c d _ =>
  tailWeight u a d * (eqBit K a c + eqBit K b c) + u a * (eqBit K b d + eqBit K c d)

def thirdPulse : Form5 K := fun a b c d _ =>
  tailWeight u a c * (eqBit K a d + eqBit K b d) + u b * eqBit K c d + u a * eqBit K b c

def lastPulse : Form5 K := fun a b c d e =>
  u a * eqBit K b c + (u d + u e) * (eqBit K a e + eqBit K b e)

lemma diagonal1 (c d e : D) (h : c ≠ d) :
    (∑ x, startPulse u x x c d e) = (∑ x, u x) + u d := by
  simp [startPulse,eqBit,h,mul_add,mul_ite,Finset.sum_add_distrib]

lemma raw1 {a b c d e : D} (h : p.balanced5 a b c d e) :
    p.rung (fun i j => startPulse u i j c d e) a b = firstPulse u a b c d e := by
  rw [p.rung_formula]
  by_cases he : a = b
  · rw [diagonal1 u c d e (p.disjoint_pairs h he).1]
    subst b
    simp only [startPulse,firstPulse,tailWeight,eqBit,ite_true]
    ring
  · simp [startPulse,firstPulse,eqBit,he,Ne.symm he]

lemma raw2 (a b c d e : D) :
    p.rung (fun i j => firstPulse u a i j d e) b c = secondPulse u a b c d e := by
  have hs : (∑ i, firstPulse u a i i d e) = tailWeight u a d := by
    simp [firstPulse,p.twice,eqBit,mul_ite]
  rw [p.rung_formula,hs]
  simp only [firstPulse,secondPulse]
  ring

include p in
lemma sum_pair (a b : D) :
    (∑ i, tailWeight u a i * (eqBit K a i + eqBit K b i)) = u a + u b := by
  rw [show (∑ i, tailWeight u a i * (eqBit K a i + eqBit K b i)) =
    tailWeight u a a + tailWeight u a b by
      simp [mul_add,eqBit,mul_ite,Finset.sum_add_distrib]]
  unfold tailWeight
  rw [p.twice,zero_add,add_left_comm (∑ i, u i),p.twice,add_zero]

lemma raw3 (a b c d e : D) :
    p.rung (fun i j => secondPulse u a b i j e) c d = thirdPulse u a b c d e := by
  have hs : (∑ i, secondPulse u a b i i e) = u a + u b := by
    simp only [secondPulse,Finset.sum_add_distrib,p.sum_pair]
    have he : (∑ i, u a * (eqBit K b i + eqBit K i i)) = 0 := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
      have he1 : (∑ i, eqBit K b i) = 1 := by simp [eqBit]
      rw [he1, show (∑ i, eqBit K i i) = 1 by simp [eqBit,p.sum_one],p.twice,mul_zero]
    rw [he,add_zero]
  rw [p.rung_formula,hs]
  have ee : eqBit K d c = eqBit K c d := by simp [eqBit,eq_comm]
  simp only [secondPulse,thirdPulse,ee]
  linear_combination u a * eqBit K c d * p.two

lemma raw4 {a b c d e : D} (h : p.balanced5 a b c d e) :
    p.rung (fun i j => thirdPulse u a b c i j) d e = lastPulse u a b c d e := by
  have hs : (∑ i, thirdPulse u a b c i i) = u b + u a * eqBit K b c := by
    have hz : (∑ i, tailWeight u a c * (eqBit K a i + eqBit K b i)) = 0 := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
      simp [eqBit,p.twice]
    have he : (∑ _ : D, u a * eqBit K b c) = u a * eqBit K b c := by
      rw [Fin.sum_univ_three,p.twice,zero_add]
    simp only [thirdPulse,Finset.sum_add_distrib,hz,zero_add,he]
    simp [eqBit,mul_ite]
  have hd : eqBit K d e * eqBit K b c = 0 := by
    by_cases he : b = c
    · subst c
      unfold balanced5 at h
      rw [add_assoc (p.c a),p.twice,add_zero] at h
      have hne : d ≠ e := by
        rintro rfl
        rw [add_assoc,p.twice,add_zero] at h
        exact p.nz _ h
      simp [eqBit,hne]
    · simp [eqBit,he]
  have hdelta : eqBit K d e + eqBit K c e = eqBit K a e + eqBit K b e := by
    have hx := p.bit_odd h e
    have hr (x : D) : eqBit K e x = eqBit K x e := by simp [eqBit,eq_comm]
    rw [hr a,hr b,hr c,hr d,show eqBit K e e = 1 by simp [eqBit]] at hx
    have hy := p.twice (eqBit K a e + eqBit K b e)
    linear_combination hx - hy
  have hw : tailWeight u a c + u b = u d + u e := by
    have hsum := p.sum_five h u
    unfold tailWeight
    linear_combination -hsum + (u a + u b + u c) * p.two
  rw [p.rung_formula,hs]
  simp only [thirdPulse,lastPulse]
  linear_combination u a * hd + u b * hdelta + (eqBit K a e + eqBit K b e) * hw

end Palette
end Xinghan.Boundary
