import FourEntries
import MinimumTwelve
namespace Xinghan.Twelve.New.Four
open Finset
set_option maxHeartbeats 2000000

theorem signed (w : ℕ →₀ ℚ) (hw : allowed 90575705220 w) :
    (2:ℚ)*residual 90575705220 w 59399726437 +
    (-1:ℚ)*residual 90575705220 w 30478369561 +
    (-1:ℚ)*residual 90575705220 w 31653867569 +
    (-1:ℚ)*residual 90575705220 w 34919743097 +
    (-1:ℚ)*residual 90575705220 w 35680416839 +
    (1:ℚ)*residual 90575705220 w 45287791379 +
    (1:ℚ)*residual 90575705220 w 45287704139 +
    (1:ℚ)*residual 90575705220 w 45287852881 +
    (1:ℚ)*residual 90575705220 w 45287838767 +
    (4/3:ℚ)*residual 90575705220 w 45287716909 +
    (4/3:ℚ)*residual 90575705220 w 45287670529 +
    (4/3:ℚ)*residual 90575705220 w 45287662799 = 6 := by
  have v0 := entry0.2 w hw
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,hw.1] at v0
  have v1 := entry1.2 w hw
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,hw.1] at v1
  have v2 := entry2.2 w hw
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,hw.1] at v2
  have v3 := entry3.2 w hw
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,hw.1] at v3
  have v4 := entry4.2 w hw
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,hw.1] at v4
  have v5 := entry5.2 w hw
  rw [sum_insert (by decide),sum_singleton,hw.1] at v5
  have v6 := entry6.2 w hw
  rw [sum_insert (by decide),sum_singleton,hw.1] at v6
  have v7 := entry7.2 w hw
  rw [sum_insert (by decide),sum_singleton,hw.1] at v7
  have v8 := entry8.2 w hw
  rw [sum_insert (by decide),sum_singleton,hw.1] at v8
  have v9 := entry9.2 w hw
  rw [sum_insert (by decide),sum_singleton,hw.1] at v9
  have v10 := entry10.2 w hw
  rw [sum_insert (by decide),sum_singleton,hw.1] at v10
  have v11 := entry11.2 w hw
  rw [sum_insert (by decide),sum_singleton,hw.1] at v11
  rw [v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10,v11]
  ring

theorem lower (w : ℕ →₀ ℚ) (hw : allowed 90575705220 w) :
    27/13 ≤ energy 90575705220 sample w := by
  change 27/13 ≤ ∑ p ∈ sample, (residual 90575705220 w p)^2
  rw [sample,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  have h := signed w hw
  linarith only [h,
    sq_nonneg (residual 90575705220 w 59399726437 - (9/13)),
    sq_nonneg (residual 90575705220 w 30478369561 - (-9/26)),
    sq_nonneg (residual 90575705220 w 31653867569 - (-9/26)),
    sq_nonneg (residual 90575705220 w 34919743097 - (-9/26)),
    sq_nonneg (residual 90575705220 w 35680416839 - (-9/26)),
    sq_nonneg (residual 90575705220 w 45287791379 - (9/26)),
    sq_nonneg (residual 90575705220 w 45287704139 - (9/26)),
    sq_nonneg (residual 90575705220 w 45287852881 - (9/26)),
    sq_nonneg (residual 90575705220 w 45287838767 - (9/26)),
    sq_nonneg (residual 90575705220 w 45287716909 - (6/13)),
    sq_nonneg (residual 90575705220 w 45287670529 - (6/13)),
    sq_nonneg (residual 90575705220 w 45287662799 - (6/13))]

theorem certificate : Evidence 90575705220 sample := by
  refine ⟨fun p hp => (members p hp).1,fun p hp => (members p hp).2,?_⟩
  intro w hw
  exact le_trans (by norm_num : (2:ℚ) ≤ 27/13) (lower w hw)

noncomputable def best : ℕ →₀ ℚ :=
  Finsupp.single 1 (1) +
  Finsupp.single 401 (-17/26) +
  Finsupp.single 409 (-17/26) +
  Finsupp.single 433 (-17/26) +
  Finsupp.single 439 (-17/26) +
  Finsupp.single 773 (-7/13) +
  Finsupp.single 164009 (5/13) +
  Finsupp.single 173633 (5/13) +
  Finsupp.single 176039 (5/13) +
  Finsupp.single 177097 (5/13) +
  Finsupp.single 179551 (5/13) +
  Finsupp.single 190087 (5/13)

theorem best_allowed : allowed 90575705220 best := by
  constructor
  · norm_num [best,Finsupp.single_apply]
  intro t ht
  have inc : t ∈ ({1,401,409,433,439,773,164009,173633,176039,177097,179551,190087} : Finset ℕ) := by
    by_contra h
    simp only [mem_insert,mem_singleton,not_or] at h
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11⟩ := h
    apply (Finsupp.mem_support_iff.mp ht)
    simp [best,Ne.symm n0,Ne.symm n1,Ne.symm n2,Ne.symm n3,Ne.symm n4,Ne.symm n5,Ne.symm n6,Ne.symm n7,Ne.symm n8,Ne.symm n9,Ne.symm n10,Ne.symm n11]
  simp only [mem_insert,mem_singleton] at inc
  rcases inc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp
  · refine ⟨by decide,prime401.squarefree,?_⟩
    rw [prime401.primeFactors]
    decide
  · refine ⟨by decide,prime409.squarefree,?_⟩
    rw [prime409.primeFactors]
    decide
  · refine ⟨by decide,prime433.squarefree,?_⟩
    rw [prime433.primeFactors]
    decide
  · refine ⟨by decide,prime439.squarefree,?_⟩
    rw [prime439.primeFactors]
    decide
  · refine ⟨by decide,prime773.squarefree,?_⟩
    rw [prime773.primeFactors]
    decide
  · have e : (∏ q ∈ ({401,409} : Finset ℕ), q) = 164009 := by decide
    have k := prodOK 90575705220 {401,409} (by
      simp only [mem_insert,mem_singleton]
      rintro q (rfl|rfl)
      · exact ⟨prime401,by decide⟩
      · exact ⟨prime409,by decide⟩)
    rw [e] at k
    exact ⟨by decide,k.1,k.2.1⟩
  · have e : (∏ q ∈ ({401,433} : Finset ℕ), q) = 173633 := by decide
    have k := prodOK 90575705220 {401,433} (by
      simp only [mem_insert,mem_singleton]
      rintro q (rfl|rfl)
      · exact ⟨prime401,by decide⟩
      · exact ⟨prime433,by decide⟩)
    rw [e] at k
    exact ⟨by decide,k.1,k.2.1⟩
  · have e : (∏ q ∈ ({401,439} : Finset ℕ), q) = 176039 := by decide
    have k := prodOK 90575705220 {401,439} (by
      simp only [mem_insert,mem_singleton]
      rintro q (rfl|rfl)
      · exact ⟨prime401,by decide⟩
      · exact ⟨prime439,by decide⟩)
    rw [e] at k
    exact ⟨by decide,k.1,k.2.1⟩
  · have e : (∏ q ∈ ({409,433} : Finset ℕ), q) = 177097 := by decide
    have k := prodOK 90575705220 {409,433} (by
      simp only [mem_insert,mem_singleton]
      rintro q (rfl|rfl)
      · exact ⟨prime409,by decide⟩
      · exact ⟨prime433,by decide⟩)
    rw [e] at k
    exact ⟨by decide,k.1,k.2.1⟩
  · have e : (∏ q ∈ ({409,439} : Finset ℕ), q) = 179551 := by decide
    have k := prodOK 90575705220 {409,439} (by
      simp only [mem_insert,mem_singleton]
      rintro q (rfl|rfl)
      · exact ⟨prime409,by decide⟩
      · exact ⟨prime439,by decide⟩)
    rw [e] at k
    exact ⟨by decide,k.1,k.2.1⟩
  · have e : (∏ q ∈ ({433,439} : Finset ℕ), q) = 190087 := by decide
    have k := prodOK 90575705220 {433,439} (by
      simp only [mem_insert,mem_singleton]
      rintro q (rfl|rfl)
      · exact ⟨prime433,by decide⟩
      · exact ⟨prime439,by decide⟩)
    rw [e] at k
    exact ⟨by decide,k.1,k.2.1⟩
theorem at1 : best 1 = (1 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at401 : best 401 = (-17/26 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at409 : best 409 = (-17/26 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at433 : best 433 = (-17/26 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at439 : best 439 = (-17/26 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at773 : best 773 = (-7/13 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at164009 : best 164009 = (5/13 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at173633 : best 173633 = (5/13 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at176039 : best 176039 = (5/13 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at177097 : best 177097 = (5/13 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at179551 : best 179551 = (5/13 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at190087 : best 190087 = (5/13 : ℚ) := by norm_num [best,Finsupp.single_apply]

theorem equality : energy 90575705220 sample best = 27/13 := by
  change (∑ p ∈ sample, (residual 90575705220 best p)^2) = 27/13
  rw [sample,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  have h0 := entry0.2 best best_allowed
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,at1,at401,at409,at433,at439,at164009,at173633,at176039,at177097,at179551,at190087] at h0
  have h1 := entry1.2 best best_allowed
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,at1,at409,at433,at439,at773,at177097,at179551,at190087] at h1
  have h2 := entry2.2 best best_allowed
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,at1,at401,at433,at439,at773,at173633,at176039,at190087] at h2
  have h3 := entry3.2 best best_allowed
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,at1,at401,at409,at439,at773,at164009,at176039,at179551] at h3
  have h4 := entry4.2 best best_allowed
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,at1,at401,at409,at433,at773,at164009,at173633,at177097] at h4
  have h5 := entry5.2 best best_allowed
  rw [sum_insert (by decide),sum_singleton,at1,at401] at h5
  have h6 := entry6.2 best best_allowed
  rw [sum_insert (by decide),sum_singleton,at1,at409] at h6
  have h7 := entry7.2 best best_allowed
  rw [sum_insert (by decide),sum_singleton,at1,at433] at h7
  have h8 := entry8.2 best best_allowed
  rw [sum_insert (by decide),sum_singleton,at1,at439] at h8
  have h9 := entry9.2 best best_allowed
  rw [sum_insert (by decide),sum_singleton,at1,at773] at h9
  have h10 := entry10.2 best best_allowed
  rw [sum_insert (by decide),sum_singleton,at1,at773] at h10
  have h11 := entry11.2 best best_allowed
  rw [sum_insert (by decide),sum_singleton,at1,at773] at h11
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num

theorem exact_value : IsLeast {v : ℚ | ∃ w, allowed 90575705220 w ∧ energy 90575705220 sample w = v} (27/13) := by
  refine ⟨⟨best,best_allowed,equality⟩,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact lower w hw

end Xinghan.Twelve.New.Four
