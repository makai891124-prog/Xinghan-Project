import EdgeCounts
import LucasRows

namespace Xinghan.Twelve
open Finset Parity

def Entry (N p : ℕ) (S : Finset ℕ) : Prop :=
  (p ∈ activeRows N 3 ∧ Even N p) ∧
  ∀ w, allowed N w → residual N w p = ∑ d ∈ S, w d

theorem row {N p : ℕ} {F S : Finset ℕ}
    (hp : p.Prime) (hi : N ≤ 3*p ∧ 3*p ≤ 2*N ∧ p < N)
    (hN : ∏ q ∈ F, q = N-p)
    (hf : ∀ q ∈ F, Nat.Prime q)
    (hk : F.card = 2 ∨ F.card = 4)
    (ha : ∃ q ∈ F, q^3 ≤ N)
    (hs : ∀ d ∈ S, d ∣ N-p)
    (test : ∀ T ∈ (F.filter (fun q => q^3 ≤ N)).powerset,
      (∏ q ∈ T, q)^2 ≤ N → (∏ q ∈ T, q) ∈ S) :
    Entry N p S := by
  have n : N-p ≠ 0 := by omega
  have f : (N-p).primeFactors = F := by rw [← hN,Nat.primeFactors_prod hf]
  have sf : Squarefree (N-p) := by
    have t := Nat.squarefree_prod_primeFactors (N-p)
    rwa [f,hN] at t
  refine ⟨⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hi.2.2,hp,hi.1,hi.2.1⟩,?_⟩,
    sf,by rw [f];exact hk⟩,?_⟩
  · obtain ⟨q,h,g⟩ := ha
    exact nonempty_iff_ne_empty.mp ⟨q,mem_filter.mpr ⟨by rw [f];exact h,g⟩⟩
  intro w hw
  symm
  apply sum_subset
  · exact fun d hd => Nat.mem_divisors.mpr ⟨hs d hd,n⟩
  intro d hd h
  by_contra e
  obtain ⟨cost,k,vis⟩ := hw.2 d (Finsupp.mem_support_iff.mpr e)
  have eq := Nat.prod_primeFactors_of_squarefree k
  have sub := Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 n
  rw [f] at sub
  have r := test d.primeFactors (mem_powerset.mpr (fun q hq =>
    mem_filter.mpr ⟨sub hq,vis q hq⟩))
  rw [eq] at r
  exact h (r cost)

end Xinghan.Twelve
