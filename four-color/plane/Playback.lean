import Echo

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical Fin.CommRing
variable {I R : Type} [Fintype R]


/-- All signs of the column projections, summed over independent row
    readings. This uses integers and no complex-valued approximation. -/
def dualTotal (A : R → I → Digit) (l : List I) : ℤ :=
  ∑ y, visibility A l y

theorem all_echoes (A : R → I → Digit) (l : List I) (even : evenSlots l = true)
    (nz : ¬ (3 : ℤ) ∣ dualTotal A l) (c : R → Digit) : echo A l c ≠ 0 := by
  have h : (3 : ℤ) ∣ echo A l c + dualTotal A l := by
    rw [echo,dualTotal,← Finset.sum_add_distrib]
    apply Finset.dvd_sum
    intro y _
    rw [signal,even,ite_eq_left rfl,← mul_add_one]
    exact dvd_mul_of_dvd_right (wave_mod _) _
  intro he
  rw [he,zero_add] at h
  exact nz h

theorem echo_child (A : R → I → Digit) (l : List I) (i : I) (c : R → Digit)
    (h : echo A (i :: l) c ≠ 0) :
    echo A l (c + column A i) ≠ 0 ∨ echo A l (c - column A i) ≠ 0 := by
  by_contra hn
  have hs := not_or.mp hn
  have he := echo_step A i l c
  rw [not_not.mp hs.1,not_not.mp hs.2,sub_zero] at he
  exact (mul_ne_zero (gain_live _) h) he.symm

variable [Fintype I]

def resultVec (A : R → I → Digit) (s : I → Digit) (r : R) : Digit := dot (A r) s

omit [Fintype R] in
lemma result_add (A : R → I → Digit) (s t : I → Digit) :
    resultVec A (s+t) = resultVec A s + resultVec A t :=
  funext fun _ => dot_add_right _ _ _

def pulse (i : I) (a : Digit) : I → Digit := Pi.single i a

omit [Fintype I] in
lemma pulse_on (i : I) (a : Digit) : pulse i a i = a := by simp [pulse]

omit [Fintype I] in
lemma pulse_off {j i : I} (h : j ≠ i) (a : Digit) : pulse i a j = 0 := by
  simp [pulse,h]

omit [Fintype R] in
lemma basis_response (A : R → I → Digit) (i : I) (a : Digit) (r : R) :
    resultVec A (pulse i a) r = A r i * a := by
  unfold resultVec dot
  rw [Finset.sum_eq_single i]
  · rw [pulse_on]
  · intro j _ h
    rw [pulse_off h,mul_zero]
  · simp

def Exactly (s : I → Digit) (l : List I) : Prop := ∀ j, s j ≠ 0 ↔ j ∈ l

omit [Fintype I] in
lemma Exactly.cons {s : I → Digit} {l : List I} (hs : Exactly s l)
    {i : I} (hi : i ∉ l) {a : Digit} (ha : a ≠ 0) :
    Exactly (s + pulse i a) (i :: l) := by
  intro j
  by_cases h : j = i
  · subst j
    have he := not_not.mp (mt (hs i).mp hi)
    simp [he,pulse_on,ha]
  · rw [Pi.add_apply,pulse_off h,add_zero,hs,List.mem_cons]
    simp [h]

/-- Choose each sign by retaining a nonzero dual reading. At the empty
    list the residual vector has to vanish by character orthogonality. -/
theorem echo_recover (A : R → I → Digit) (l : List I) (distinct : l.Nodup)
    (c : R → Digit) (h : echo A l c ≠ 0) :
    ∃ s, Exactly s l ∧ resultVec A s = c := by
  induction l generalizing c with
  | nil =>
    refine ⟨0,fun _ => by simp,?_⟩
    rw [empty_echo A c h]
    funext r
    simp [resultVec,dot]
  | cons i l ih =>
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp distinct
    rcases echo_child A l i c h with h1|h2
    · obtain ⟨s,hs,he⟩ := ih hd _ h1
      refine ⟨_,hs.cons hx (show (-1 : Digit) ≠ 0 by decide),?_⟩
      rw [result_add,he]
      funext r
      rw [Pi.add_apply,Pi.add_apply,basis_response,mul_neg_one]
      exact add_neg_cancel_right _ _
    · obtain ⟨s,hs,he⟩ := ih hd _ h2
      refine ⟨_,hs.cons hx (show (1 : Digit) ≠ 0 by decide),?_⟩
      rw [result_add,he]
      funext r
      rw [Pi.add_apply,Pi.sub_apply,basis_response,mul_one]
      exact sub_add_cancel _ _

/-- A nonzero echo controls a subset, with the complementary entries frozen. -/
theorem frozen_recover (A : R → I → Digit) (l : List I) (distinct : l.Nodup)
    (s : I → Digit) (hs : ∀ i, s i = 0 ↔ i ∈ l) (c : R → Digit)
    (h : echo A l (c - resultVec A s) ≠ 0) :
    ∃ t, Live t ∧ resultVec A t = c ∧ ∀ i, i ∉ l → t i = s i := by
  obtain ⟨v,hv,e⟩ := echo_recover A l distinct _ h
  have fix (i : I) (hi : i ∉ l) : (v+s) i = s i := by
    rw [Pi.add_apply,not_not.mp (mt (hv i).mp hi),zero_add]
  refine ⟨v+s,?_,by rw [result_add,e,sub_add_cancel],fix⟩
  intro i
  by_cases hi : i ∈ l
  · rw [Pi.add_apply,(hs i).mpr hi,add_zero]
    exact (hv i).mpr hi
  · rw [fix _ hi]
    exact mt (hs i).mp hi

end Xinghan.Plane
