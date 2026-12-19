import EdgeCounts
namespace Xinghan.Twelve
open Finset Parity

def level (k e : ℕ) (u v : ℚ) := 1 - (k:ℚ)*(1-u) + (e:ℚ)*v

def signal (N p : ℕ) (u v : ℚ) :=
  level (lab N p).card (edges N (lab N p)).card u v

def cost (N : ℕ) (u v : ℚ) (B : Pattern) (z : ℚ) (R : Pattern) : ℚ :=
  (if R.card = 1 then 1-u else 0) -
    (if R.card = 2 ∧ (∏ q ∈ R, q)^2 ≤ N then v + (if B=R then z else 0) else 0)

variable {N : ℕ} {I : Finset ℕ}

theorem expand (N : ℕ) (A B : Pattern) (u v z : ℚ) :
    1 - ∑ R ∈ A.powerset, cost N u v B z R =
      level A.card (edges N A).card u v + if B ∈ edges N A then z else 0 := by
  have h : A.powerset.filter (fun R => R.card = 1) = A.powersetCard 1 := by
    ext; simp
  have e : A.powerset.filter (fun R => R.card = 2 ∧ (∏ q ∈ R, q)^2 ≤ N) = edges N A := by
    ext; simp [edges,and_assoc]
  unfold cost
  rw [sum_sub_distrib,← sum_filter,← sum_filter,h,e,sum_add_distrib,sum_const,sum_const,
    card_powersetCard,Nat.choose_one_right,nsmul_eq_mul,nsmul_eq_mul,sum_ite_eq]
  unfold level
  ring

theorem pointwise (hn : 0 < N) (sub : I ⊆ activeRows N 3) (u v z : ℚ) (B : Pattern) :
    ∃ w, allowed N w ∧ ∀ p ∈ I, residual N w p = signal N p u v + if B ∈ edges N (lab N p) then z else 0 := by
  let T := I.biUnion (lab N)
  let Q := T.powerset.filter fun R => cost N u v B z R ≠ 0
  have hv (A : Pattern) (ha : A ∈ Q) : ∀ p ∈ A, p.Prime ∧ p^3 ≤ N := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_powerset.mp (mem_filter.mp ha).1 hp)
    exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  obtain ⟨w,hw,hd,hr⟩ := realizeWeights N Q (cost N u v B z) hn (by
    intro A ha
    have m := (mem_filter.mp ha).2
    by_cases i : A.card = 1
    · refine ⟨card_pos.mp (by omega),hv A ha,?_⟩
      obtain ⟨q,rfl⟩ := card_eq_one.mp i
      rw [prod_singleton]
      have f := hv _ ha q (by simp)
      exact le_trans (Nat.pow_le_pow_right f.1.pos (by decide : 2 ≤ 3)) f.2
    have g : A.card = 2 ∧ (∏ p ∈ A, p)^2 ≤ N := by
      by_contra k
      simp [cost,i,k] at m
    exact ⟨card_pos.mp (by omega),hv A ha,g.2⟩)
  refine ⟨w,⟨hw,hd⟩,?_⟩
  intro p hp
  have he := hr (N-p) (activeNZ N 3 _ (sub hp))
  have eq : (∑ R ∈ Q.filter (fun R => R ⊆ Xinghan.small N (N-p)), cost N u v B z R) =
      ∑ R ∈ (lab N p).powerset, cost N u v B z R := by
    apply sum_subset
    · exact fun R h => mem_powerset.mpr (mem_filter.mp h).2
    intro R h hq
    by_contra hnz
    have inc : lab N p ⊆ T := fun q hq => mem_biUnion.mpr ⟨p,hp,hq⟩
    exact hq (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_powerset.mpr ((mem_powerset.mp h).trans inc),hnz⟩,mem_powerset.mp h⟩)
  rw [residual,he,eq,expand,signal]

theorem attain (hn : 0 < N) (sub : I ⊆ activeRows N 3) (u v z : ℚ) (B : Pattern) :
    ∃ w, allowed N w ∧ energy N I w =
      ∑ p ∈ I, (signal N p u v + if B ∈ edges N (lab N p) then z else 0)^2 := by
  obtain ⟨w,hw,h⟩ := pointwise hn sub u v z B
  exact ⟨w,hw,sum_congr rfl (fun p hp => congrArg (fun r : ℚ => r^2) (h p hp))⟩

theorem plain (hn : 0 < N) (sub : I ⊆ activeRows N 3) (u v : ℚ) :
    ∃ w, allowed N w ∧ energy N I w = ∑ p ∈ I, (signal N p u v)^2 := by
  simpa using attain hn sub u v 0 ∅

end Xinghan.Twelve
