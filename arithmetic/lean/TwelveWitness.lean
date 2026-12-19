import Entries
namespace Xinghan.Twelve
open Finset

def sample : Finset ℕ := {666011504723,409723134413,367156286579,356880069311,362551289369,499999965629,499999782341,499999938707,499999694009,499998699671,499999455479,499999566113}
theorem members (p : ℕ) (hp : p ∈ sample) : p ∈ activeRows 1000000000000 3 ∧ Even 1000000000000 p := by
  simp only [sample,mem_insert,mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact entry0.1
  · exact entry1.1
  · exact entry2.1
  · exact entry3.1
  · exact entry4.1
  · exact entry5.1
  · exact entry6.1
  · exact entry7.1
  · exact entry8.1
  · exact entry9.1
  · exact entry10.1
  · exact entry11.1

theorem signed (w : ℕ →₀ ℚ) (hw : allowed 1000000000000 w) :
    (2:ℚ)*residual 1000000000000 w 666011504723 +
    (-1:ℚ)*residual 1000000000000 w 409723134413 +
    (-1:ℚ)*residual 1000000000000 w 367156286579 +
    (-1:ℚ)*residual 1000000000000 w 356880069311 +
    (-1:ℚ)*residual 1000000000000 w 362551289369 +
    (1:ℚ)*residual 1000000000000 w 499999965629 +
    (1:ℚ)*residual 1000000000000 w 499999782341 +
    (1:ℚ)*residual 1000000000000 w 499999938707 +
    (1:ℚ)*residual 1000000000000 w 499999694009 +
    (1:ℚ)*residual 1000000000000 w 499998699671 +
    (2:ℚ)*residual 1000000000000 w 499999455479 +
    (1:ℚ)*residual 1000000000000 w 499999566113 = 6 := by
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

theorem sample_cost (w : ℕ →₀ ℚ) (hw : allowed 1000000000000 w) :
    2 ≤ energy 1000000000000 sample w := by
  change 2 ≤ ∑ p ∈ sample, (residual 1000000000000 w p)^2
  rw [sample,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  have h := signed w hw
  linarith only [h,
    sq_nonneg (3*residual 1000000000000 w 666011504723 - (2)),
    sq_nonneg (3*residual 1000000000000 w 409723134413 - (-1)),
    sq_nonneg (3*residual 1000000000000 w 367156286579 - (-1)),
    sq_nonneg (3*residual 1000000000000 w 356880069311 - (-1)),
    sq_nonneg (3*residual 1000000000000 w 362551289369 - (-1)),
    sq_nonneg (3*residual 1000000000000 w 499999965629 - (1)),
    sq_nonneg (3*residual 1000000000000 w 499999782341 - (1)),
    sq_nonneg (3*residual 1000000000000 w 499999938707 - (1)),
    sq_nonneg (3*residual 1000000000000 w 499999694009 - (1)),
    sq_nonneg (3*residual 1000000000000 w 499998699671 - (1)),
    sq_nonneg (3*residual 1000000000000 w 499999455479 - (2)),
    sq_nonneg (3*residual 1000000000000 w 499999566113 - (1))]

theorem sample_card : sample.card = 12 := by decide +kernel

end Xinghan.Twelve
