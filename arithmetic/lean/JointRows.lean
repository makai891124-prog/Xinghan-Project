import Frontier

namespace Xinghan.JointRows
open Xinghan.Uniform Finset

/-- An arbitrary choice of rows with a fixed label count. In particular,
we are free to drop all one-label rows. -/
def layer (N j d : ℕ) (Q P : Finset ℕ) : Prop :=
  pack N j P ∧ ∀ p ∈ P, label N p ⊆ Q ∧ (label N p).card = d

def inside (N : ℕ) (P U : Finset ℕ) :=
  P.filter fun p => label N p ⊆ U

def outside (N : ℕ) (T U : Finset ℕ) :=
  T.filter fun p => Disjoint (label N p) U

def high (Q : Finset ℕ) (w : ℕ →₀ ℚ) (c : ℚ) :=
  Q.filter fun q => -c ≤ w q

variable {N j : ℕ} {Q P T : Finset ℕ} {w : ℕ →₀ ℚ} {c : ℚ}

theorem pair_loss (hp : layer N j 2 Q P) (hw : allowed N w) (hc : 2*c ≤ 1) :
    ((inside N P (high Q w c)).card : ℚ) * (1-2*c)^2 ≤
      energy N (inside N P (high Q w c)) w := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p h => ?_
  obtain ⟨hP,hu⟩ := mem_filter.mp h
  rw [thinRow _ _ (activeNZ _ _ _ (hp.1.1 hP)) w hw.1 hw.2 (hp.1.2 p hP).2]
  have hq : ∑ _q ∈ label N p, -c ≤ ∑ q ∈ label N p, w q :=
    sum_le_sum fun q hq => (mem_filter.mp (hu hq)).2
  rw [sum_const,(hp.2 p hP).2,nsmul_eq_mul] at hq
  norm_num at hq
  apply pow_le_pow_left₀ (sub_nonneg.mpr hc) _ 2
  change _ ≤ 1 + ∑ q ∈ label N p,w q
  linarith only [hq]

theorem triple_loss (ht : layer N j 3 Q T) (hw : allowed N w) (hc : 1 ≤ 3*c) :
    ((outside N T (high Q w c)).card : ℚ) * (3*c-1)^2 ≤
      energy N (outside N T (high Q w c)) w := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p h => ?_
  obtain ⟨hT,hu⟩ := mem_filter.mp h
  rw [thinRow _ _ (activeNZ _ _ _ (ht.1.1 hT)) w hw.1 hw.2 (ht.1.2 p hT).2]
  have hq : ∑ q ∈ label N p,w q ≤ ∑ _q ∈ label N p, -c := by
    refine sum_le_sum fun q hq => le_of_not_ge ?_
    intro hge
    exact disjoint_left.mp hu hq (mem_filter.mpr ⟨(ht.2 p hT).1 hq,hge⟩)
  rw [sum_const,(ht.2 p hT).2,nsmul_eq_mul] at hq
  norm_num at hq
  rw [← neg_sq (1 + _)]
  apply pow_le_pow_left₀ (sub_nonneg.mpr hc) _ 2
  change _ ≤ -(1 + ∑ q ∈ label N p,w q)
  linarith only [hq]

/-- Every legal weight vector selects one bipartition with a small total
number of internal pairs and external triples. The sets of rows must
be disjoint, but neither multiplicities nor shared labels cost extra. -/
theorem partition_bound (hp : layer N j 2 Q P) (ht : layer N j 3 Q T)
    (hw : allowed N w) (hl : 1 ≤ 3*c) (hu : 2*c ≤ 1) :
    ∃ U ⊆ Q, ((inside N P U).card : ℚ) * (1-2*c)^2 +
      ((outside N T U).card : ℚ) * (3*c-1)^2 ≤ energy N (activeRows N j) w := by
  let U := high Q w c
  refine ⟨U,filter_subset _ _,(add_le_add (pair_loss hp hw hu) (triple_loss ht hw hl)).trans ?_⟩
  have hd : Disjoint (inside N P U) (outside N T U) := by
    refine disjoint_left.mpr fun p a b => ?_
    have h₁ := (hp.2 p (mem_filter.mp a).1).2
    have h₂ := (ht.2 p (mem_filter.mp b).1).2
    omega
  have hsub : inside N P U ∪ outside N T U ⊆ activeRows N j :=
    union_subset ((filter_subset _ _).trans hp.1.1) ((filter_subset _ _).trans ht.1.1)
  unfold energy
  rw [← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

theorem delete_bound (hp : layer N j 2 Q P) (ht : layer N j 3 Q T)
    (hw : allowed N w) (he : energy N (activeRows N j) w < 2) :
    ∃ U ⊆ Q, (inside N P U).card + (outside N T U).card ≤ 49 := by
  obtain ⟨U,hU,h⟩ := partition_bound hp ht hw (c:=2/5) (by norm_num) (by norm_num)
  refine ⟨U,hU,?_⟩
  have hl : ((inside N P U).card : ℚ) + ((outside N T U).card : ℚ) < 50 := by linarith
  have hh : (inside N P U).card + (outside N T U).card < 50 := by exact_mod_cast hl
  omega

theorem robust (hp : layer N j 2 Q P) (ht : layer N j 3 Q T)
    (h : ∀ U ⊆ Q, 50 ≤ (inside N P U).card + (outside N T U).card)
    (hw : allowed N w) : 2 ≤ energy N (activeRows N j) w := by
  by_contra! he
  obtain ⟨U,hU,hbad⟩ := delete_bound hp ht hw he
  exact (show 49 < 50 by decide).not_ge ((h U hU).trans hbad)

/-- At requested multiplicity h, count how many partner observations
are missing after clipping the surplus on each exact pair. -/
def deficit (N h : ℕ) (Q P : Finset ℕ) :=
  ∑ A ∈ Q.powersetCard 2, (h - (P.filter (fun p => label N p = A)).card)

def degree (N : ℕ) (T : Finset ℕ) (q : ℕ) :=
  (T.filter (fun p => q ∈ label N p)).card

def second (N : ℕ) (Q T : Finset ℕ) :=
  ∑ q ∈ Q, (degree N T q)^2

theorem internal_bound (N h : ℕ) (P : Finset ℕ) {U Q : Finset ℕ} (hu : U ⊆ Q) :
    h * U.card.choose 2 ≤ deficit N h Q P + (inside N P U).card := by
  let count (A : Finset ℕ) := (P.filter fun p => label N p = A).card
  have hs : U.powersetCard 2 ⊆ Q.powersetCard 2 := by
    intro A ha
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp ha).1.trans hu,(mem_powersetCard.mp ha).2⟩
  calc
    _ = ∑ _A ∈ U.powersetCard 2, h := by simp [card_powersetCard,mul_comm]
    _ ≤ ∑ A ∈ U.powersetCard 2, (h - count A + count A) :=
      sum_le_sum fun A _ => by omega
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine Nat.add_le_add (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)) ?_
      unfold count
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_le_card (fun p hp => mem_filter.mpr
        ⟨(mem_filter.mp hp).1,(mem_powersetCard.mp (mem_filter.mp hp).2).1⟩)

theorem hit_bound (N : ℕ) (T U : Finset ℕ) :
    T.card - (outside N T U).card ≤ ∑ q ∈ U, degree N T q := by
  have hs : T \ outside N T U ⊆ U.biUnion (fun q => T.filter fun p => q ∈ label N p) := by
    intro p hp
    obtain ⟨hT,hno⟩ := mem_sdiff.mp hp
    have hd : ¬Disjoint (label N p) U := fun h => hno (mem_filter.mpr ⟨hT,h⟩)
    obtain ⟨q,hq,hU⟩ := not_disjoint_iff.mp hd
    exact mem_biUnion.mpr ⟨q,hU,mem_filter.mpr ⟨hT,hq⟩⟩
  rw [← card_sdiff_of_subset (show outside N T U ⊆ T from filter_subset _ _)]
  exact (card_le_card hs).trans card_biUnion_le

theorem external_bound (N : ℕ) (T : Finset ℕ) {U Q : Finset ℕ} (hu : U ⊆ Q) :
    (T.card - (outside N T U).card)^2 ≤ U.card * second N Q T := by
  have hc := hit_bound N T U
  have hm : (∑ q ∈ U, degree N T q)^2 ≤ U.card * ∑ q ∈ U, (degree N T q)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℕ)) (degree N T)
  exact (Nat.pow_le_pow_left hc 2).trans (hm.trans (Nat.mul_le_mul_left _
    (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => Nat.zero_le _))))

/-- The coloring can be eliminated entirely. The two aggregate defects
then have to be simultaneously attainable at the same cardinality k,
with a *shared* exceptional budget of at most 49 rows. -/
theorem scarcity (hp : layer N j 2 Q P) (ht : layer N j 3 Q T)
    (hw : allowed N w) (he : energy N (activeRows N j) w < 2) :
    ∃ k ≤ Q.card, ∃ a b : ℕ, a + b ≤ 49 ∧
      (∀ h : ℕ, h * k.choose 2 ≤ deficit N h Q P + a) ∧
      (T.card-b)^2 ≤ k * second N Q T := by
  obtain ⟨U,hU,hsmall⟩ := delete_bound hp ht hw he
  exact ⟨U.card,card_le_card hU,_,_,hsmall,fun h => internal_bound N h P hU,external_bound N T hU⟩

/-- Scalar criterion. No bound on the per-label solo count is needed. -/
def dense (N j : ℕ) : Prop :=
  ∃ Q P T : Finset ℕ, layer N j 2 Q P ∧ layer N j 3 Q T ∧
    ∃ k h : ℕ, deficit N h Q P + 49 < h * (k+1).choose 2 ∧
      k * second N Q T < (T.card - 49)^2

theorem dense_bound (h : dense N j) (hw : allowed N w) :
    2 ≤ energy N (activeRows N j) w := by
  by_contra! he
  obtain ⟨Q,P,T,hp,ht,k,m,hP,hT⟩ := h
  obtain ⟨l,_,a,b,hab,h₁,h₂⟩ := scarcity hp ht hw he
  rcases le_or_gt l k with h | h
  · apply hT.not_ge
    exact (Nat.pow_le_pow_left (Nat.sub_le_sub_left (show b ≤ 49 by omega) T.card) 2).trans
      (h₂.trans (Nat.mul_le_mul_right _ h))
  · apply hP.not_ge
    exact (Nat.mul_le_mul_left m (Nat.choose_le_choose 2 h)).trans
      ((h₁ m).trans (Nat.add_le_add_left (by omega) _))

theorem refute (j K : ℕ) (hj : 3 ≤ j)
    (hs : ∀ m : ℕ, 2 < m → K ≤ 2*m → j^3 < 2*m → 4 ∣ 2*m →
      Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) → shortFalls m j → dense (2*m) j) :
    ¬ Prepared := by
  refine Parity.frontier.mpr ⟨j,hj,K,fun m hm hk hn h4 hs' hg => ?_⟩
  by_cases hf : shortFalls m j
  · exact Or.inr ((Parity.complete _ _ (by omega)).mpr
      fun _ hw => dense_bound (hs m hm hk hn h4 hs' hg hf) hw)
  · unfold shortFalls at hf
    push Not at hf
    exact Or.inl hf

/-- An alternative to the second moment. The maximum contribution of k
labels is bounded by m*k plus the sum of all excesses over m. The best
m is a kth largest degree, so this truncation has no loss on the sorted
list of degrees. -/
def excess (N m : ℕ) (Q T : Finset ℕ) :=
  ∑ q ∈ Q, (degree N T q - m)

theorem trimming (N m : ℕ) (T : Finset ℕ) {U Q : Finset ℕ} (hu : U ⊆ Q) :
    T.card - (outside N T U).card ≤ U.card * m + excess N m Q T := by
  refine (hit_bound N T U).trans ?_
  calc
    _ ≤ ∑ q ∈ U, (m + (degree N T q - m)) := sum_le_sum fun _ _ => by omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => Nat.zero_le _)) _

def trimmed (N j : ℕ) : Prop :=
  ∃ Q P T : Finset ℕ, layer N j 2 Q P ∧ layer N j 3 Q T ∧
    ∃ k h m : ℕ, deficit N h Q P + 49 < h * (k+1).choose 2 ∧
      k * m + excess N m Q T + 49 < T.card

theorem trimmed_bound (h : trimmed N j) (hw : allowed N w) :
    2 ≤ energy N (activeRows N j) w := by
  by_contra! he
  obtain ⟨Q,P,T,hp,ht,k,l,m,hP,hT⟩ := h
  obtain ⟨U,hU,hab⟩ := delete_bound hp ht hw he
  have hk : U.card ≤ k := by
    by_contra! h
    exact hP.not_ge ((Nat.mul_le_mul_left l (Nat.choose_le_choose 2 h)).trans
      ((internal_bound N l P hU).trans (Nat.add_le_add_left (by omega) _)))
  have hl := (trimming N m T hU).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right m hk) _)
  omega

theorem refute_trimmed (j K : ℕ) (hj : 3 ≤ j)
    (hs : ∀ m : ℕ, 2 < m → K ≤ 2*m → j^3 < 2*m → 4 ∣ 2*m →
      Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) → shortFalls m j → trimmed (2*m) j) :
    ¬ Prepared := by
  refine Parity.frontier.mpr ⟨j,hj,K,fun m hm hk hn h4 hs' hg => ?_⟩
  by_cases hf : shortFalls m j
  · exact Or.inr ((Parity.complete _ _ (by omega)).mpr
      fun _ hw => trimmed_bound (hs m hm hk hn h4 hs' hg hf) hw)
  · unfold shortFalls at hf
    push Not at hf
    exact Or.inl hf

end Xinghan.JointRows
