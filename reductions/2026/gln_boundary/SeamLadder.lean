import SeamRung

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)

/-! Four rungs after one split. All calculations are field identities.
There is no list of boundary colourings to check. -/

def unequal (a b : D) := p.c a ^ 2 * p.c b + p.c a * p.c b ^ 2
def bit (a b : D) : K := if a=b then 0 else 1

lemma unequal_pow (a b : D) : p.unequal a b = (p.c a + p.c b)^3 := by
  have h : (p.c a + p.c b)^2 = p.c a ^ 2 + p.c b ^ 2 := by rw [add_sq,p.two]; ring
  calc
    _ = p.c a ^ 3 + p.c b ^ 3 + p.unequal a b := by rw [p.cube,p.cube,p.twice,zero_add]
    _ = _ := by rw [pow_succ (p.c a + _),h,unequal]; ring

lemma unequal_bit (a b : D) : p.unequal a b = bit a b := by
  rw [p.unequal_pow,bit]
  by_cases ha : a = b
  · simp [ha,p.twice]
  · obtain ⟨d,hd⟩ := p.onto (p.c a + p.c b) (by
      rw [ne_eq,p.add_zero_iff]
      exact fun h => ha (p.injective h))
    rw [← hd,p.cube,ite_eq_right ha]

@[simp] lemma unequal_self (a : D) : p.unequal a a = 0 := by simp [p.unequal_bit,bit]

lemma unequal_one {a b : D} (h : a ≠ b) : p.unequal a b = 1 := by simp [p.unequal_bit,bit,h]

include p in
lemma sum_one : (∑ _ : D, (1 : K)) = 1 := by
  rw [Fin.sum_univ_three,p.twice,zero_add]

lemma swap1 (a b c : D) :
    p.rung (fun u _ => p.unequal a u) b c = p.unequal a c := by
  by_cases h : b = c
  · subst b
    rw [p.rung_eq]
    simp only [unequal,Finset.sum_add_distrib,← Finset.mul_sum,p.sum_c,p.sum_c_sq]
    ring
  · rw [p.rung_ne _ h]

def second (a b c : D) :=
  p.c a * p.c b * p.c c + p.c b ^ 2 * p.c c + p.c a ^ 2 * p.c b ^ 2 * p.c c ^ 2

lemma weighted_unequal (u c : D) :
    p.c u * p.unequal u c = p.c c + p.c u ^ 2 * p.c c ^ 2 := by
  rw [unequal, mul_add, ← mul_assoc, ← pow_succ', p.cube]
  ring

lemma second_form (a b c : D) :
    p.second a b c = p.c a ^ 2 * (p.unequal a b * p.c c + p.c b ^ 2 * p.c c ^ 2) := by
  unfold second unequal
  linear_combination -(p.c a * p.c b * p.c c + p.c b ^ 2 * p.c c) * p.cube a

lemma swap2 (a b c : D) :
    p.dotted (fun u _ => p.unequal u c) a b = p.second a b c := by
  rw [p.second_form]
  by_cases h : a = b
  · subst b
    rw [p.dotted_eq]
    have he : (∑ u, p.c u * p.unequal u c) = p.c c := by
      simp only [p.weighted_unequal,Finset.sum_add_distrib,← Finset.sum_mul,p.sum_c_sq,
        zero_mul,add_zero,Fin.sum_univ_three,p.twice,zero_add]
    rw [he,p.unequal_self,zero_mul,zero_add,unequal]
    linear_combination p.c a ^ 2 * p.c c * p.two - p.c a * p.c c ^ 2 * p.cube a
  · rw [p.dotted_ne _ h,p.unequal_one h,p.weighted_unequal,one_mul]

def third (a b c : D) :=
  (1 + p.unequal a b) + p.c a * p.c b * p.c c

lemma third_form (a b c : D) : p.third a b c =
    1 + p.c a ^ 2 * p.c b + p.c a * p.c c ^ 2 * p.unequal b c := by
  unfold third unequal
  linear_combination -(p.c a * p.c b ^ 2 + p.c a * p.c b * p.c c) * p.cube c

lemma second_diag (a u : D) :
    p.c u * p.second a u u = p.c a + p.c u + p.c a ^ 2 * p.c u ^ 2 := by
  unfold second
  linear_combination (p.c a + p.c u + p.c a ^ 2 * p.c u ^ 2) * p.cube u

lemma sum_diag (a : D) : (∑ u, p.c u * p.second a u u) = p.c a := by
  simp only [p.second_diag,Finset.sum_add_distrib,← Finset.mul_sum,p.sum_c,p.sum_c_sq,
    mul_zero,add_zero,Fin.sum_univ_three,p.twice,zero_add]

lemma swap3 (a b c : D) :
    p.dotted (fun u v => p.second a u v) b c = p.third a b c := by
  rw [p.third_form]
  by_cases h : b = c
  · subst b
    rw [p.dotted_eq,p.sum_diag,p.unequal_self,mul_zero,add_zero,second]
    linear_combination (p.c a * p.c c ^ 2) * p.two + (1 + p.c a ^ 2 * p.c c) * p.cube c
  · rw [p.dotted_ne _ h,p.unequal_one h,mul_one,second]
    linear_combination (p.c a * p.c c ^ 2 + p.c c ^ 3 + p.c a ^ 2 * p.c b * p.c c ^ 3)
      * p.cube b + (1 + p.c a ^ 2 * p.c b) * p.cube c

lemma swap4 (a b c : D) :
    p.rung (fun u v => p.third u v c) a b = p.c a * p.c b * p.c c := by
  by_cases h : a = b
  · subst b
    rw [p.rung_eq]
    have he : (∑ u, p.third u u c) = 1 := by
      simp only [third,p.unequal_self,add_zero,Finset.sum_add_distrib,← sq,
        ← Finset.sum_mul,p.sum_c_sq,p.sum_one,zero_mul,add_zero]
    rw [he, third,p.unequal_self,add_zero,add_comm _ (1 : K),← add_assoc,p.twice,zero_add]
  · rw [p.rung_ne _ h,third,p.unequal_one (Ne.symm h),p.twice,zero_add,mul_comm (p.c b)]

end Palette
end Xinghan.Boundary
