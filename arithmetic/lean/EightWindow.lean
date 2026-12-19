import SparseEight
import SplitGate
import Filtered
open Finset
namespace Xinghan.Eight
open Parity Mixed Voltage

variable {N j : ℕ} {z : ℕ → ℚ}

def liveSupport (N j : ℕ) (z : ℕ → ℚ) :=
  (activeRows N j).filter (fun p => z p ≠ 0)

theorem hit_zero (hn : 0 < N) (h : blind N j z) (B : Finset ℕ)
    (ne : B.Nonempty) (bd : (∏ a ∈ B, a)^2 ≤ N) :
    hitSum (liveSupport N j z) z (fun p => B ⊆ lab N p) = 0 := by
  unfold hitSum
  rw [sum_subset (show liveSupport N j z ⊆ activeRows N j from filter_subset _ _)
    (fun p hp ho => by
      have zp : z p = 0 := by by_contra e; exact ho (mem_filter.mpr ⟨hp,e⟩)
      simp [zp])]
  by_cases ex : ∃ p ∈ activeRows N j, B ⊆ lab N p
  · obtain ⟨p,_,hp⟩ := ex
    have good := fun a ha => univ_mem.mp (inside N p (hp (show a ∈ B from ha)))
    obtain ⟨sf,hf,he⟩ := prodOK N B good
    have hd := prodNotOne B (fun a ha => (good a ha).1) ne
    refine Eq.trans ?_ ((dualColumns N j hn z).mp ((blind_iff N j hn z).mp h) _ hd ⟨bd,sf,hf⟩)
    exact sum_congr rfl fun i hi => by
      by_cases e : B ⊆ small N (N-i) <;> simp [lab,he _ (activeNZ _ _ i hi),e]
  exact sum_eq_zero fun p hp => ite_eq_right (fun e => ex ⟨p,hp,e⟩)

theorem true_balance (hn : 0 < N) (h : blind N j z) :
    Balance N (liveSupport N j z) (lab N) z := by
  refine ⟨fun i hi => nonempty_iff_ne_empty.mpr (mem_filter.mp (mem_filter.mp hi).1).2,
    ?_,?_,?_⟩
  · intro i hi B hb
    have good := fun a ha => univ_mem.mp (inside N i (hb (show a ∈ B from ha)))
    have nz := activeNZ _ _ i (mem_filter.mp hi).1
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero nz)
      (((prodOK N B good).2.2 _ nz).mpr hb)).trans (Nat.sub_le _ _)
  · intro a
    by_cases ex : ∃ i ∈ liveSupport N j z, a ∈ lab N i
    · obtain ⟨i,_,hi⟩ := ex
      obtain ⟨pr,ha⟩ := univ_mem.mp (inside N i hi)
      have le := (Nat.pow_le_pow_right pr.pos (show 2 ≤ 3 by decide)).trans ha
      simpa using hit_zero hn h {a} (by simp) (by simpa using le)
    exact sum_eq_zero fun i hi => ite_eq_right (fun e => ex ⟨i,hi,e⟩)
  · intro a b ab le
    simpa [insert_subset_iff] using hit_zero hn h {a,b} (by simp) (by simpa [ab] using le)

theorem support_minimum (hn : 0 < N) (h : blind N j z)
    (hz : 0 < power N j z) (hs : 2*power N j z ≤ (mass N j z)^2) :
    8 ≤ (liveSupport N j z).card := by
  have off (p) (hp : p ∈ activeRows N j) (ho : p ∉ liveSupport N j z) : z p = 0 := by
    by_contra e
    exact ho (mem_filter.mpr ⟨hp,e⟩)
  have sm : ∑ p ∈ liveSupport N j z, z p = mass N j z := sum_subset (filter_subset _ _) off
  have sp : ∑ p ∈ liveSupport N j z, (z p)^2 = power N j z :=
    sum_subset (filter_subset _ _) (fun p hp ho => by simp [off p hp ho])
  exact minimum (true_balance hn h) (by rw [sp]; exact hz) (by rw [sm,sp]; exact hs)
end Xinghan.Eight
