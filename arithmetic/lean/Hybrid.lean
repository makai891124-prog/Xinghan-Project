import Seven
import JointRowsCounting

namespace Xinghan.Marker
open Finset Parity JointRows

variable {ι : Type} {I : Finset ι} {D : ι → Design}
variable {N j : ℕ} {w : ℕ →₀ ℚ} {Q P T : Finset ℕ}

/-- A design must never use any cell confined to the separate set Q. -/
def separate (I : Finset ι) (D : ι → Design) (Q : Pattern) :=
  ∀ i ∈ I, ∀ A ∈ board (D i), ¬ A ⊆ Q

theorem local_spend (c : Pattern → ℚ)
    (hc : ∀ p ∈ activeRows N j, residual N w p =
      response (cheap N (activeRows N j)) c (lab N p))
    (cap : Enough N j I D) (sep : separate I D Q) (Z : Finset ℕ)
    (hz : Z ⊆ activeRows N j) (hq : ∀ p ∈ Z, lab N p ⊆ Q) :
    (∑ i ∈ I, demand (D i) (fun A => (response (cheap N (activeRows N j)) c A)^2)) +
      energy N Z w ≤ energy N (activeRows N j) w := by
  let f := response (cheap N (activeRows N j)) c
  let g := fun A : Pattern => if A ⊆ Q then 0 else (f A)^2
  have bound := cap g (fun A => by dsimp [g]; split <;> [exact le_rfl; exact sq_nonneg _])
  have step (i : ι) (hi : i ∈ I) :
      demand (D i) (fun A => (f A)^2) = demand (D i) g := by
    rw [← tabulate _ _ (Subset.refl (board (D i))) (fun A => (f A)^2),
        ← tabulate _ _ (Subset.refl (board (D i))) g]
    exact sum_congr rfl fun A ha => by simp [g,sep i hi A ha]
  change (∑ i ∈ I, demand (D i) (fun A => (f A)^2)) + _ ≤ _
  rw [sum_congr rfl step]
  refine (add_le_add_left bound _).trans ?_
  have hsum : energy N Z w =
      ∑ p ∈ activeRows N j, if p ∈ Z then (residual N w p)^2 else 0 := by
    rw [← sum_filter,show (activeRows N j).filter (fun p => p ∈ Z) = Z by
      ext p; exact mem_filter.trans ⟨fun a => a.2,fun hp => ⟨hz hp,hp⟩⟩]
    rfl
  rw [hsum,← sum_add_distrib]
  change _ ≤ ∑ p ∈ activeRows N j, (residual N w p)^2
  refine sum_le_sum fun p hp => ?_
  rw [hc p hp]
  by_cases h : p ∈ Z
  · simp [g,hq p h,h]
  · simp only [g,h,ite_false,add_zero]
    split
    · exact sq_nonneg _
    · exact le_rfl

/-- Two simultaneous lower bounds, adding the contributions on distinct
rows. The same legal weights must pay for the two populations. -/
theorem hybrid (fit : ∀ i ∈ I, Fits (D i) (cheap N (activeRows N j)))
    (cap : Enough N j I D) (sep : separate I D Q)
    (hp : layer N j 2 Q P) (ht : layer N j 3 Q T)
    (B : ℕ) (marg : ∀ U ⊆ Q, B ≤ (inside N P U).card + (outside N T U).card)
    (hw : allowed N w) (s : ℚ) :
    2*s*signal I D - s^2*spend I D + (B:ℚ)/25 ≤ energy N (activeRows N j) w := by
  let U := high Q w (2/5)
  let Z := inside N P U ∪ outside N T U
  have hz : Z ⊆ activeRows N j :=
    union_subset ((filter_subset _ _).trans hp.1.1) ((filter_subset _ _).trans ht.1.1)
  have hq (p : ℕ) (h : p ∈ Z) : lab N p ⊆ Q := by
    rcases mem_union.mp h with hl|hr
    · exact (hp.2 _ (mem_filter.mp hl).1).1
    · exact (ht.2 _ (mem_filter.mp hr).1).1
  have hZ : (B:ℚ)/25 ≤ energy N Z w := by
    have he := add_le_add (pair_loss hp hw (c:=2/5) (by norm_num))
      (triple_loss ht hw (c:=2/5) (by norm_num))
    have hd : Disjoint (inside N P U) (outside N T U) := by
      refine disjoint_left.mpr fun p h₁ h₂ => ?_
      have h₃ := (hp.2 p (mem_filter.mp h₁).1).2
      have h₄ := (ht.2 p (mem_filter.mp h₂).1).2
      omega
    have hm : (B:ℚ) ≤ ((inside N P U).card:ℚ) + ((outside N T U).card:ℚ) := by
      exact_mod_cast marg U (filter_subset _ _)
    have hu : energy N Z w = energy N (inside N P U) w + energy N (outside N T U) w :=
      sum_union hd
    rw [hu]
    apply le_trans _ he
    unfold U at hm
    linarith
  let G := cheap N (activeRows N j)
  obtain ⟨c,hc⟩ := compressRows N _ (activeNZ N j) w hw
  have hresp : ∀ p ∈ activeRows N j, residual N w p = response G c (lab N p) := by
    intro p hp
    simp only [response,G,Pi.sub_apply,Pi.one_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,lab,residual,hc p hp]
  have grant := local_spend c hresp cap sep Z hz hq
  have charge : 2*s*signal I D ≤ (∑ i ∈ I, demand (D i) (fun A => (response G c A)^2)) +
      s^2*spend I D := by
    rw [signal,spend,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have x := estimate (D i) (response G c) (-s)
    rw [constant_response (D i) G (fit i hi),neg_sq] at x
    rw [show 2*s*((((D i).base.card):ℚ)-1) =
      2*(-s)*(1-((D i).base.card:ℚ)) by ring]
    exact x
  unfold G at charge
  linarith only [grant,hZ,charge]

def combined (n r : ℕ) : Prop :=
  ∃ (I : Finset ℕ) (D : ℕ → Design) (Q P T : Finset ℕ) (B : ℕ) (s : ℚ),
    (∀ i ∈ I, Fits (D i) (cheap n (activeRows n r))) ∧ Enough n r I D ∧
    separate I D Q ∧ layer n r 2 Q P ∧ layer n r 3 Q T ∧
    (∀ U ⊆ Q, B ≤ (inside n P U).card + (outside n T U).card) ∧
    2 ≤ 2*s*signal I D - s^2*spend I D + (B:ℚ)/25

theorem combination (h : combined N j) (hw : allowed N w) :
    2 ≤ energy N (activeRows N j) w := by
  obtain ⟨I,D,Q,P,T,B,s,hf,hc,hs,hp,ht,hm,h⟩ := h
  exact h.trans (hybrid hf hc hs hp ht B hm hw s)

theorem combined_refute (K : ℕ) (hj : 3 ≤ j)
    (h : ∀ m : ℕ, 2 < m → K ≤ 2*m → j^3 < 2*m → 4 ∣ 2*m →
      Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) → shortFalls m j →
      combined (2*m) j) : ¬ Prepared := by
  rw [jointReduction]
  intro g
  obtain ⟨m,hm,hk,hn,h4,hs,hg,hf,hr⟩ := g j hj K
  apply (obstruction_iff (2*m) j (by omega)).mp _ hr
  exact (complete _ _ (by omega)).mpr fun _ hw => combination (h m hm hk hn h4 hs hg hf) hw

end Xinghan.Marker
