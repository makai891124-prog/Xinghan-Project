import MinimumTwelve
namespace Xinghan.Twelve
open Finset

noncomputable def best : ℕ →₀ ℚ :=
  Finsupp.single 1 (1) +
  Finsupp.single 733 (-2/3) +
  Finsupp.single 739 (-2/3) +
  Finsupp.single 751 (-2/3) +
  Finsupp.single 821 (-2/3) +
  Finsupp.single 1399 (-2/3) +
  Finsupp.single 1423 (-1/3) +
  Finsupp.single 1451 (-2/3) +
  Finsupp.single 601793 (1) +
  Finsupp.single 554989 (4/3)

theorem best_allowed : allowed 1000000000000 best := by
  constructor
  · norm_num [best,Finsupp.single_apply]
  intro t ht
  have inc : t ∈ ({1,733,739,751,821,1399,1423,1451,601793,554989} : Finset ℕ) := by
    by_contra h
    simp only [mem_insert,mem_singleton,not_or] at h
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9⟩ := h
    apply (Finsupp.mem_support_iff.mp ht)
    simp [best,Finsupp.single_apply,Ne.symm n0,Ne.symm n1,Ne.symm n2,Ne.symm n3,Ne.symm n4,Ne.symm n5,Ne.symm n6,Ne.symm n7,Ne.symm n8,Ne.symm n9]
  simp only [mem_insert,mem_singleton] at inc
  rcases inc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp
  · refine ⟨by decide,prime733.squarefree,?_⟩
    rw [prime733.primeFactors]
    decide
  · refine ⟨by decide,prime739.squarefree,?_⟩
    rw [prime739.primeFactors]
    decide
  · refine ⟨by decide,prime751.squarefree,?_⟩
    rw [prime751.primeFactors]
    decide
  · refine ⟨by decide,prime821.squarefree,?_⟩
    rw [prime821.primeFactors]
    decide
  · refine ⟨by decide,prime1399.squarefree,?_⟩
    rw [prime1399.primeFactors]
    decide
  · refine ⟨by decide,prime1423.squarefree,?_⟩
    rw [prime1423.primeFactors]
    decide
  · refine ⟨by decide,prime1451.squarefree,?_⟩
    rw [prime1451.primeFactors]
    decide
  · have e : (∏ q ∈ ({733,821} : Finset ℕ), q) = 601793 := by decide
    have k := prodOK 1000000000000 {733,821} (by
      simp only [mem_insert,mem_singleton]
      rintro q (rfl|rfl)
      · exact ⟨prime733,by decide⟩
      · exact ⟨prime821,by decide⟩)
    rw [e] at k
    exact ⟨by decide,k.1,k.2.1⟩
  · have e : (∏ q ∈ ({739,751} : Finset ℕ), q) = 554989 := by decide
    have k := prodOK 1000000000000 {739,751} (by
      simp only [mem_insert,mem_singleton]
      rintro q (rfl|rfl)
      · exact ⟨prime739,by decide⟩
      · exact ⟨prime751,by decide⟩)
    rw [e] at k
    exact ⟨by decide,k.1,k.2.1⟩
theorem at1 : best 1 = (1 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at733 : best 733 = (-2/3 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at739 : best 739 = (-2/3 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at751 : best 751 = (-2/3 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at821 : best 821 = (-2/3 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at1399 : best 1399 = (-2/3 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at1423 : best 1423 = (-1/3 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at1451 : best 1451 = (-2/3 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at601793 : best 601793 = (1 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at554989 : best 554989 = (4/3 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at541687 : best 541687 = (0 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at550483 : best 550483 = (0 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at606719 : best 606719 = (0 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at616571 : best 616571 = (0 : ℚ) := by norm_num [best,Finsupp.single_apply]

theorem equality : energy 1000000000000 sample best = 2 := by
  change (∑ p ∈ sample, (residual 1000000000000 best p)^2) = 2
  rw [sample,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  have h0 := entry0.2 best best_allowed
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,at1,at733,at739,at751,at821,at541687,at550483,at554989,at601793,at606719,at616571] at h0
  have h1 := entry1.2 best best_allowed
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,at1,at733,at739,at751,at1451,at541687,at550483,at554989] at h1
  have h2 := entry2.2 best best_allowed
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,at1,at733,at739,at821,at1423,at541687,at601793,at606719] at h2
  have h3 := entry3.2 best best_allowed
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,at1,at733,at751,at821,at1423,at550483,at601793,at616571] at h3
  have h4 := entry4.2 best best_allowed
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,at1,at739,at751,at821,at1399,at554989,at606719,at616571] at h4
  have h5 := entry5.2 best best_allowed
  rw [sum_insert (by decide),sum_singleton,at1,at733] at h5
  have h6 := entry6.2 best best_allowed
  rw [sum_insert (by decide),sum_singleton,at1,at739] at h6
  have h7 := entry7.2 best best_allowed
  rw [sum_insert (by decide),sum_singleton,at1,at751] at h7
  have h8 := entry8.2 best best_allowed
  rw [sum_insert (by decide),sum_singleton,at1,at821] at h8
  have h9 := entry9.2 best best_allowed
  rw [sum_insert (by decide),sum_singleton,at1,at1399] at h9
  have h10 := entry10.2 best best_allowed
  rw [sum_insert (by decide),sum_singleton,at1,at1423] at h10
  have h11 := entry11.2 best best_allowed
  rw [sum_insert (by decide),sum_singleton,at1,at1451] at h11
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num

end Xinghan.Twelve
