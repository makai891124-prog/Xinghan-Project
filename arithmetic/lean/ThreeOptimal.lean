import ThreeEntries
import MinimumTwelve
namespace Xinghan.Twelve.New.Three
open Finset
set_option maxHeartbeats 2000000

theorem signed (w : ℕ →₀ ℚ) (hw : allowed 60383803480 w) :
    (2:ℚ)*residual 60383803480 w 38645375789 +
    (-1:ℚ)*residual 60383803480 w 20520147251 +
    (-1:ℚ)*residual 60383803480 w 21161385689 +
    (-1:ℚ)*residual 60383803480 w 21782321063 +
    (-1:ℚ)*residual 60383803480 w 20901838151 +
    (1:ℚ)*residual 60383803480 w 30191807507 +
    (1:ℚ)*residual 60383803480 w 30191879099 +
    (1:ℚ)*residual 60383803480 w 30191794433 +
    (1:ℚ)*residual 60383803480 w 30191874809 +
    (3/2:ℚ)*residual 60383803480 w 30191347037 +
    (3/2:ℚ)*residual 60383803480 w 30191165327 +
    (1:ℚ)*residual 60383803480 w 30191899373 = 6 := by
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

theorem lower (w : ℕ →₀ ℚ) (hw : allowed 60383803480 w) :
    72/35 ≤ energy 60383803480 sample w := by
  change 72/35 ≤ ∑ p ∈ sample, (residual 60383803480 w p)^2
  rw [sample,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  have h := signed w hw
  linarith only [h,
    sq_nonneg (residual 60383803480 w 38645375789 - (24/35)),
    sq_nonneg (residual 60383803480 w 20520147251 - (-12/35)),
    sq_nonneg (residual 60383803480 w 21161385689 - (-12/35)),
    sq_nonneg (residual 60383803480 w 21782321063 - (-12/35)),
    sq_nonneg (residual 60383803480 w 20901838151 - (-12/35)),
    sq_nonneg (residual 60383803480 w 30191807507 - (12/35)),
    sq_nonneg (residual 60383803480 w 30191879099 - (12/35)),
    sq_nonneg (residual 60383803480 w 30191794433 - (12/35)),
    sq_nonneg (residual 60383803480 w 30191874809 - (12/35)),
    sq_nonneg (residual 60383803480 w 30191347037 - (18/35)),
    sq_nonneg (residual 60383803480 w 30191165327 - (18/35)),
    sq_nonneg (residual 60383803480 w 30191899373 - (12/35))]

theorem certificate : Evidence 60383803480 sample := by
  refine ⟨fun p hp => (members p hp).1,fun p hp => (members p hp).2,?_⟩
  intro w hw
  exact le_trans (by norm_num : (2:ℚ) ≤ 72/35) (lower w hw)

noncomputable def best : ℕ →₀ ℚ :=
  Finsupp.single 1 (1) +
  Finsupp.single 367 (-23/35) +
  Finsupp.single 373 (-23/35) +
  Finsupp.single 379 (-23/35) +
  Finsupp.single 419 (-23/35) +
  Finsupp.single 673 (-17/35) +
  Finsupp.single 761 (-23/35) +
  Finsupp.single 136891 (3/7) +
  Finsupp.single 139093 (3/7) +
  Finsupp.single 153773 (12/35) +
  Finsupp.single 141367 (3/7) +
  Finsupp.single 156287 (12/35) +
  Finsupp.single 158801 (12/35)

theorem best_allowed : allowed 60383803480 best := by
  constructor
  · norm_num [best,Finsupp.single_apply]
  intro t ht
  have inc : t ∈ ({1,367,373,379,419,673,761,136891,139093,153773,141367,156287,158801} : Finset ℕ) := by
    by_contra h
    simp only [mem_insert,mem_singleton,not_or] at h
    obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10,n11,n12⟩ := h
    apply (Finsupp.mem_support_iff.mp ht)
    simp [best,Ne.symm n0,Ne.symm n1,Ne.symm n2,Ne.symm n3,Ne.symm n4,Ne.symm n5,Ne.symm n6,Ne.symm n7,Ne.symm n8,Ne.symm n9,Ne.symm n10,Ne.symm n11,Ne.symm n12]
  simp only [mem_insert,mem_singleton] at inc
  rcases inc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp
  · refine ⟨by decide,prime367.squarefree,?_⟩
    rw [prime367.primeFactors]
    decide
  · refine ⟨by decide,prime373.squarefree,?_⟩
    rw [prime373.primeFactors]
    decide
  · refine ⟨by decide,prime379.squarefree,?_⟩
    rw [prime379.primeFactors]
    decide
  · refine ⟨by decide,prime419.squarefree,?_⟩
    rw [prime419.primeFactors]
    decide
  · refine ⟨by decide,prime673.squarefree,?_⟩
    rw [prime673.primeFactors]
    decide
  · refine ⟨by decide,prime761.squarefree,?_⟩
    rw [prime761.primeFactors]
    decide
  · have e : (∏ q ∈ ({367,373} : Finset ℕ), q) = 136891 := by decide
    have k := prodOK 60383803480 {367,373} (by
      simp only [mem_insert,mem_singleton]
      rintro q (rfl|rfl)
      · exact ⟨prime367,by decide⟩
      · exact ⟨prime373,by decide⟩)
    rw [e] at k
    exact ⟨by decide,k.1,k.2.1⟩
  · have e : (∏ q ∈ ({367,379} : Finset ℕ), q) = 139093 := by decide
    have k := prodOK 60383803480 {367,379} (by
      simp only [mem_insert,mem_singleton]
      rintro q (rfl|rfl)
      · exact ⟨prime367,by decide⟩
      · exact ⟨prime379,by decide⟩)
    rw [e] at k
    exact ⟨by decide,k.1,k.2.1⟩
  · have e : (∏ q ∈ ({367,419} : Finset ℕ), q) = 153773 := by decide
    have k := prodOK 60383803480 {367,419} (by
      simp only [mem_insert,mem_singleton]
      rintro q (rfl|rfl)
      · exact ⟨prime367,by decide⟩
      · exact ⟨prime419,by decide⟩)
    rw [e] at k
    exact ⟨by decide,k.1,k.2.1⟩
  · have e : (∏ q ∈ ({373,379} : Finset ℕ), q) = 141367 := by decide
    have k := prodOK 60383803480 {373,379} (by
      simp only [mem_insert,mem_singleton]
      rintro q (rfl|rfl)
      · exact ⟨prime373,by decide⟩
      · exact ⟨prime379,by decide⟩)
    rw [e] at k
    exact ⟨by decide,k.1,k.2.1⟩
  · have e : (∏ q ∈ ({373,419} : Finset ℕ), q) = 156287 := by decide
    have k := prodOK 60383803480 {373,419} (by
      simp only [mem_insert,mem_singleton]
      rintro q (rfl|rfl)
      · exact ⟨prime373,by decide⟩
      · exact ⟨prime419,by decide⟩)
    rw [e] at k
    exact ⟨by decide,k.1,k.2.1⟩
  · have e : (∏ q ∈ ({379,419} : Finset ℕ), q) = 158801 := by decide
    have k := prodOK 60383803480 {379,419} (by
      simp only [mem_insert,mem_singleton]
      rintro q (rfl|rfl)
      · exact ⟨prime379,by decide⟩
      · exact ⟨prime419,by decide⟩)
    rw [e] at k
    exact ⟨by decide,k.1,k.2.1⟩
theorem at1 : best 1 = (1 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at367 : best 367 = (-23/35 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at373 : best 373 = (-23/35 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at379 : best 379 = (-23/35 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at419 : best 419 = (-23/35 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at673 : best 673 = (-17/35 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at761 : best 761 = (-23/35 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at136891 : best 136891 = (3/7 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at139093 : best 139093 = (3/7 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at153773 : best 153773 = (12/35 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at141367 : best 141367 = (3/7 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at156287 : best 156287 = (12/35 : ℚ) := by norm_num [best,Finsupp.single_apply]
theorem at158801 : best 158801 = (12/35 : ℚ) := by norm_num [best,Finsupp.single_apply]

theorem equality : energy 60383803480 sample best = 72/35 := by
  change (∑ p ∈ sample, (residual 60383803480 best p)^2) = 72/35
  rw [sample,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  have h0 := entry0.2 best best_allowed
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,at1,at367,at373,at379,at419,at136891,at139093,at153773,at141367,at156287,at158801] at h0
  have h1 := entry1.2 best best_allowed
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,at1,at373,at379,at419,at673,at141367,at156287,at158801] at h1
  have h2 := entry2.2 best best_allowed
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,at1,at367,at379,at419,at673,at139093,at153773,at158801] at h2
  have h3 := entry3.2 best best_allowed
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,at1,at367,at373,at419,at673,at136891,at153773,at156287] at h3
  have h4 := entry4.2 best best_allowed
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton,at1,at367,at373,at379,at761,at136891,at139093,at141367] at h4
  have h5 := entry5.2 best best_allowed
  rw [sum_insert (by decide),sum_singleton,at1,at367] at h5
  have h6 := entry6.2 best best_allowed
  rw [sum_insert (by decide),sum_singleton,at1,at373] at h6
  have h7 := entry7.2 best best_allowed
  rw [sum_insert (by decide),sum_singleton,at1,at379] at h7
  have h8 := entry8.2 best best_allowed
  rw [sum_insert (by decide),sum_singleton,at1,at419] at h8
  have h9 := entry9.2 best best_allowed
  rw [sum_insert (by decide),sum_singleton,at1,at673] at h9
  have h10 := entry10.2 best best_allowed
  rw [sum_insert (by decide),sum_singleton,at1,at673] at h10
  have h11 := entry11.2 best best_allowed
  rw [sum_insert (by decide),sum_singleton,at1,at761] at h11
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11]
  norm_num

theorem exact_value : IsLeast {v : ℚ | ∃ w, allowed 60383803480 w ∧ energy 60383803480 sample w = v} (72/35) := by
  refine ⟨⟨best,best_allowed,equality⟩,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact lower w hw

end Xinghan.Twelve.New.Three
