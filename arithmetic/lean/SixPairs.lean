import FlatWitness
namespace Xinghan.Parity
open Finset

def funding (N j b : ℕ) (D : Finset ℕ) : Prop :=
  ∀ q ∈ primePool N, b * countIn N D {q} ≤
    ((activeRows N j).filter (fun p => lab N p = {q})).card

theorem pair_total {N : ℕ} {D : Finset ℕ} (hc : ∀ p ∈ D, (lab N p).card = 2) :
    (∑ q ∈ primePool N, countIn N D {q}) = 2*D.card := by
  calc
    _ = ∑ q ∈ primePool N, ∑ p ∈ D, if q ∈ lab N p then 1 else 0 := by
      refine sum_congr rfl fun q _ => ?_
      simp [countIn]
    _ = ∑ _p ∈ D, 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (inside N p)]
      simp [hc p hp]
    _ = _ := by simp [mul_comm]

/-- Inexpensive columns on a thin pair row see only its two singleton tests. -/
theorem cheap_on_pair {N j p : ℕ} (hc : (lab N p).card = 2)
    (ho : N < (∏ q ∈ lab N p, q)^2)
    (B : Pattern) (hb : B ∈ cheap N (activeRows N j)) (hs : B ⊆ lab N p) :
    B.card = 1 := by
  have hp := card_pos.mpr (mem_filter.mp (mem_filter.mp hb).1).2.1
  by_contra! h
  have he : B = lab N p := eq_of_subset_of_card_le hs (by omega)
  subst B
  exact ho.not_ge (mem_filter.mp hb).2

theorem fund_pairs {N j b : ℕ} {D : Finset ℕ}
    (hc : ∀ p ∈ D, (lab N p).card = 2)
    (ho : ∀ p ∈ D, N < (∏ q ∈ lab N p, q)^2)
    (hf : funding N j b D) :
    allocation N j b D := by
  have ex : ∀ q ∈ primePool N, ∃ X ⊆ (activeRows N j).filter (fun p => lab N p = {q}),
      X.card = b * countIn N D {q} := fun q hq => exists_subset_card_eq (hf q hq)
  choose! X hX hcard using ex
  let F := (primePool N).biUnion X
  have hv {q p : ℕ} (hq : q ∈ primePool N) (hp : p ∈ X q) :
      p ∈ activeRows N j ∧ lab N p = {q} := mem_filter.mp (hX q hq hp)
  have hh {p : ℕ} (hp : p ∈ F) : p ∈ activeRows N j ∧ (lab N p).card = 1 := by
    obtain ⟨q,hq,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hr,he⟩ := hv hq hp
    exact ⟨hr,by rw [he,card_singleton]⟩
  have hd : (↑(primePool N) : Set ℕ).PairwiseDisjoint X := by
    intro x hx y hy h
    refine disjoint_left.mpr fun p hpx hpy => h ?_
    exact singleton_inj.mp ((hv hx hpx).2.symm.trans (hv hy hpy).2)
  refine ⟨F,fun _ h => (hh h).1,disjoint_left.mpr ?_,?_,fun B hB => ?_⟩
  · intro p hp hp'
    exact absurd ((hc p hp).symm.trans (hh hp').2) (by decide)
  · rw [show F = (primePool N).biUnion X from rfl,card_biUnion hd,sum_congr rfl hcard,
        ← mul_sum,pair_total hc,mul_comm b]
  · by_cases eq : B.card = 1
    · obtain ⟨q,rfl⟩ := card_eq_one.mp eq
      have hq : q ∈ primePool N :=
        mem_powerset.mp (mem_filter.mp (mem_filter.mp hB).1).1 (mem_singleton_self _)
      have hsel : F.filter (fun p => ({q} : Pattern) ⊆ lab N p) = X q := by
        ext p
        rw [mem_filter,singleton_subset_iff]
        refine ⟨fun ⟨h,g⟩ => ?_,fun h => ⟨mem_biUnion.mpr ⟨q,hq,h⟩,by rw [(hv hq h).2]; simp⟩⟩
        obtain ⟨r,hr,hp⟩ := mem_biUnion.mp h
        rw [(hv hr hp).2,mem_singleton] at g
        rwa [g]
      exact (congrArg card hsel).trans (hcard q hq)
    · have hpos := card_pos.mpr (mem_filter.mp (mem_filter.mp hB).1).2.1
      have x : countIn N F B = 0 := by
        refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp => ?_)
        obtain ⟨h,g⟩ := mem_filter.mp hp
        have := (card_le_card g).trans_eq (hh h).2
        omega
      have y : countIn N D B = 0 := by
        refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun p hp => ?_)
        obtain ⟨h,g⟩ := mem_filter.mp hp
        exact eq (cheap_on_pair (hc p h) (ho p h) B hB g)
      rw [x,y,mul_zero]

def six (N j : ℕ) : Prop :=
  ∃ D ⊆ activeRows N j, D.card = 6 ∧ (∀ p ∈ D, (lab N p).card = 2) ∧
    (∀ p ∈ D, N < (∏ q ∈ lab N p, q)^2) ∧ funding N j 1 D

theorem six_cap {N j : ℕ} (h : six N j) : capOK N j 1 := by
  obtain ⟨D,hd,he,hc,ho,hf⟩ := h
  exact flat_witness hd (by omega) (by decide) (fund_pairs hc ho hf) (by omega)

theorem six_uniform (j K : ℕ) (hj : 3 ≤ j)
    (h : ∀ m : ℕ, 2 < m → K ≤ 2*m → j^3 < 2*m → 4 ∣ 2*m →
      Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) → shortFalls m j →
      six (2*m) j) : ¬ Prepared := by
  rw [jointReduction]
  intro g
  obtain ⟨m,hm,hk,hn,h4,hs,hg,hf,hr⟩ := g j hj K
  apply (obstruction_iff (2*m) j (by omega)).mp _ hr
  exact (complete _ _ (by omega)).mpr (cap_energy (by omega) (six_cap (h m hm hk hn h4 hs hg hf)))

end Xinghan.Parity
