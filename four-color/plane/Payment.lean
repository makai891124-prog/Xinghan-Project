import Windows

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {R I : Type}


/-- Two live choices can pay any digit, and preserve an outstanding
    nonzero reading when the two columns have opposite readings. -/
lemma choose_pair (a c r : Digit) (hc : c ≠ 0) :
    ∃ s t : Digit, s ≠ 0 ∧ t ≠ 0 ∧ s + t = r ∧ c - a*s - (-a)*t ≠ 0 := by
  have table : ∀ a c r : Digit, c ≠ 0 →
      ∃ s t : Digit, s ≠ 0 ∧ t ≠ 0 ∧ s + t = r ∧ c - a*s - (-a)*t ≠ 0 := by decide
  exact table _ _ _ hc

lemma make_live : ∀ a c : Digit, a ≠ 0 → ∃ s : Digit, s ≠ 0 ∧ c - a*s ≠ 0 := by decide

def response (A : R → I → Digit) (i : I) (s : Digit) : R → Digit :=
  fun r => A r i * s

variable [Fintype R]

lemma view_response (A : R → I → Digit) (y : R → Digit) (i : I) (s : Digit) :
    dot y (response A i s) = dot y (column A i) * s := by
  simp [response,column,dot,Finset.sum_mul,mul_assoc]

variable [Fintype I]

/-- On a given set of residual vectors W, cover all those whose linear
    reading is nonzero using precisely the switches in l. -/
def CanPay (A : R → I → Digit) (y : R → Digit)
    (l : List I) (W : (R → Digit) → Prop) : Prop :=
  ∀ c, W c → dot y c ≠ 0 → ∃ s, Exactly s l ∧ resultVec A s = c

lemma one_payment (A : R → I → Digit) (y : R → Digit) (i : I)
    {W : (R → Digit) → Prop}
    (line : ∀ c, W c → ∃ s, c = response A i s) : CanPay A y [i] W := by
  intro c hc live
  obtain ⟨s,rfl⟩ := line _ hc
  rw [view_response] at live
  have hs : s ≠ 0 := fun h => live (by rw [h,mul_zero])
  refine ⟨pulse i s,?_, funext (basis_response A i s)⟩
  intro j
  by_cases h : j = i
  · subst j
    simp [pulse_on,hs]
  · simp [pulse_off h,h]

omit [Fintype R] in
lemma affix (A : R → I → Digit) {c : R → Digit} {i : I} {l : List I}
    (hi : i ∉ l) {t : Digit} (ht : t ≠ 0)
    (h : ∃ s, Exactly s l ∧ resultVec A s = c - response A i t) :
    ∃ s, Exactly s (i :: l) ∧ resultVec A s = c := by
  obtain ⟨s,hs,he⟩ := h
  refine ⟨_,hs.cons hi ht,?_⟩
  rw [result_add,he, show resultVec A (pulse i t) = response A i t from
    funext (basis_response A i t), sub_add_cancel]

/-- Paired elimination needs no independence among the earlier columns.
    In the quotient by W, the two new columns agree after rescaling by d.
    In the retained reading, their values are opposite after that scaling. -/
theorem pair_payment (A : R → I → Digit) (y : R → Digit) {i j : I} {l : List I}
    (hi : i ∉ j :: l) (hj : j ∉ l) {W U : (R → Digit) → Prop}
    (old : CanPay A y l W) {d : Digit} (hd : d ≠ 0)
    (op : dot y (column A j) * d = -dot y (column A i))
    (step : ∀ c, U c → ∃ r, ∀ s t, s+t = r →
      W (c - response A i s - response A j (d*t))) : CanPay A y (i :: j :: l) U := by
  intro c hc live
  obtain ⟨r,hr⟩ := step c hc
  obtain ⟨s,t,hs,ht,add,keep⟩ := choose_pair (dot y (column A i)) _ r live
  apply affix A hi hs
  apply affix A hj (units _ _ hd ht)
  apply old _ (hr _ _ add)
  rw [dot_sub_right,dot_sub_right,view_response,view_response,← mul_assoc,op]
  exact keep

end Xinghan.Plane
