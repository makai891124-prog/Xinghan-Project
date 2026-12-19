import ReuseMass

namespace Xinghan.Red
open Finset
open scoped Classical
abbrev Pattern := Finset ℕ

structure Blocks where
  idx : Finset ℕ
  band : ℕ → Pattern
  cap : ℕ → ℕ
  disj : (↑idx : Set ℕ).PairwiseDisjoint band

namespace Blocks

variable (B : Blocks)

def pool := B.idx.biUnion B.band

def valid (A : Pattern) := ∀ i ∈ B.idx, (A ∩ B.band i).card ≤ B.cap i

def quiet (A : Pattern) := ∃ i ∈ B.idx, (A ∩ B.band i).Nonempty ∧
    (A ∩ B.band i).card ≤ B.cap i

noncomputable def alt (A : Pattern) : ℤ :=
  ∑ S ∈ A.powerset.filter B.valid, (-1:ℤ)^S.card

theorem cost {u : ℕ → ℕ} (h : ∀ i ∈ B.idx, 1 ≤ u i ∧ ∀ q ∈ B.band i, q ≤ u i)
    {A : Pattern} (ha : A ⊆ B.pool) (hv : B.valid A) :
    (∏ p ∈ A, p) ≤ ∏ i ∈ B.idx, (u i)^(B.cap i) := by
  have e : A = B.idx.biUnion (fun i => A ∩ B.band i) := by
    ext x
    simp only [mem_biUnion,mem_inter]
    exact ⟨fun hx => (mem_biUnion.mp (ha hx)).imp (fun _ a => ⟨a.1,hx,a.2⟩),
      fun ⟨_,_,h,_⟩ => h⟩
  have hd : (↑B.idx : Set ℕ).PairwiseDisjoint (fun i => A ∩ B.band i) := by
    intro i hi j hj hn
    exact Disjoint.mono inter_subset_right inter_subset_right (B.disj hi hj hn)
  calc
    _ = ∏ i ∈ B.idx, ∏ p ∈ A ∩ B.band i, p := by
      conv => lhs; rw [e,prod_biUnion hd]
    _ ≤ _ := by
      apply prod_le_prod
      intro i hi
      calc
        _ ≤ ∏ _p ∈ A ∩ B.band i, u i := prod_le_prod (fun p hp => (h i hi).2 p (mem_inter.mp hp).2)
        _ ≤ (u i)^(B.cap i) := by
          rw [prod_const]
          exact Nat.pow_le_pow_right (h i hi).1 (hv i hi)

theorem cancel {A : Pattern} (hq : B.quiet A) : B.alt A = 0 := by
  obtain ⟨i,hi,⟨p,hp⟩,hc⟩ := hq
  obtain ⟨hpa,hpi⟩ := mem_inter.mp hp
  have h (S : Pattern) (hs : S ⊆ A) : B.valid (insert p S) ↔ B.valid S := by
    constructor
    · intro e j hj
      exact (card_le_card (inter_subset_inter_right (subset_insert p S))).trans (e j hj)
    intro e j hj
    by_cases hne : i = j
    · subst j
      exact (card_le_card (inter_subset_inter_right (insert_subset hpa hs))).trans hc
    have hn : p ∉ B.band j := disjoint_left.mp (B.disj hi hj hne) hpi
    have he : insert p S ∩ B.band j = S ∩ B.band j := by
      ext x
      by_cases eq : x = p <;> simp [eq,hn]
    rw [he]
    exact e j hj
  unfold alt
  rw [sum_filter,← insert_erase hpa,sum_powerset_insert (notMem_erase p A),← sum_add_distrib]
  apply sum_eq_zero
  intro S hS
  have hn : p ∉ S := fun hm => (notMem_erase p A) (mem_powerset.mp hS hm)
  have hs := (mem_powerset.mp hS).trans (erase_subset p A)
  by_cases he : B.valid S <;> simp [h S hs,card_insert_of_notMem hn,pow_succ,he]

theorem realize {N : ℕ} (hn : 0 < N) (hp : B.pool ⊆ primePool N)
    (u : ℕ → ℕ) (hu : ∀ i ∈ B.idx, 1 ≤ u i ∧ ∀ q ∈ B.band i, q ≤ u i)
    (hc : (∏ i ∈ B.idx, (u i)^(B.cap i))^2 ≤ N) :
    ∃ w, allowed N w ∧ ∀ z : ℕ, z ≠ 0 →
      (∑ d ∈ z.divisors, w d) = (B.alt (small N z ∩ B.pool) : ℚ) := by
  let Q := B.pool.powerset.filter (fun A => A.Nonempty ∧ B.valid A)
  let c := fun A : Pattern => -((-1:ℚ)^A.card)
  have hQ : ∀ A ∈ Q, A.Nonempty ∧ (∀ p ∈ A, Nat.Prime p ∧ p^3 ≤ N) ∧
      (∏ p ∈ A, p)^2 ≤ N := by
    intro A hA
    obtain ⟨ha,he,hv⟩ := mem_filter.mp hA
    have hs := mem_powerset.mp ha
    exact ⟨he,fun p h => univ_mem.mp (hp (hs h)),(Nat.pow_le_pow_left (B.cost hu hs hv) _).trans hc⟩
  obtain ⟨w,h1,hw,he⟩ := realizeWeights N Q c hn hQ
  refine ⟨w,⟨h1,hw⟩,fun z hz => ?_⟩
  let R := (small N z ∩ B.pool).powerset.filter B.valid
  have h0 : ∅ ∈ R := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [valid]⟩
  have eq : Q.filter (fun A => A ⊆ small N z) = R.erase ∅ := by
    ext A
    simp only [Q,R,mem_filter,mem_erase,mem_powerset,subset_inter_iff,nonempty_iff_ne_empty]
    tauto
  rw [he z hz,eq,alt,Int.cast_sum]
  change 1 - _ = ∑ A ∈ R, _
  rw [← add_sum_erase _ _ h0]
  simp [c,sum_neg_distrib]

end Blocks
end Xinghan.Red
