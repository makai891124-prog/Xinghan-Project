import MarkerLedger

namespace Xinghan.Marker
open Finset Parity

/-- No auxiliary cell of a four-factor design is itself a four-factor cell. -/
theorem only_base (D : Design) (pairs : ∀ B ∈ D.sets, B.card = 2)
    (A : Pattern) (ha : 4 ≤ A.card) :
    demand D (cell A) = cell A D.base := by
  have s : (∑ q ∈ D.base, cell A {q}) = 0 := by
    refine sum_eq_zero fun q _ => ite_eq_right ?_
    intro e
    rw [← e,card_singleton] at ha
    omega
  have r : (∑ B ∈ D.sets, ∑ X ∈ B.powerset, cell A (insert (D.mark B) X)) = 0 := by
    refine sum_eq_zero fun B hb => sum_eq_zero fun X hx => ite_eq_right ?_
    intro he
    have hi := card_insert_le (D.mark B) X
    have h := card_le_card (mem_powerset.mp hx)
    rw [pairs B hb] at h
    rw [he] at hi
    omega
  rw [demand,s,r,add_zero,add_zero]

/-- A local capacity test. An actual base row is consumed once. For
a lower-order cell the test pays for seven copies of its local use. -/
def usable (N j p : ℕ) : Prop :=
  ∃ D : Design, D.base = lab N p ∧ D.base.card = 4 ∧ D.sets.card ≤ 6 ∧
    (∀ B ∈ D.sets, B.card = 2) ∧ Fits D (cheap N (activeRows N j)) ∧
      ∀ A : Pattern, A.card ≤ 3 → 7 * demand D (cell A) ≤ freq N j A

noncomputable def candidates (N j : ℕ) := by
  classical
  exact (activeRows N j).filter (usable N j)

theorem seven (N j : ℕ) (h : 7 ≤ (candidates N j).card)
    (w : ℕ →₀ ℚ) (hw : allowed N w) :
    63 ≤ 29 * energy N (activeRows N j) w := by
  classical
  obtain ⟨I,hi,hn⟩ := exists_subset_card_eq h
  have hf : ∀ i ∈ I, usable N j i := fun i h => (mem_filter.mp (hi h)).2
  unfold usable at hf
  let inst : Nonempty Design := ⟨⟨∅,∅,fun _ => 0⟩⟩
  choose! D hd using hf
  have ha : Enough N j I D := by
    rw [capacity_iff]
    intro A _
    by_cases hA : 4 ≤ A.card
    · have hs : I ⊆ activeRows N j := hi.trans (filter_subset _ _)
      rw [← cell_count]
      calc
        _ = ∑ p ∈ I, cell A (lab N p) := by
          refine sum_congr rfl fun p h => ?_
          rw [only_base _ (hd p h).2.2.2.1 _ hA,(hd p h).1]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
          by unfold cell; split <;> norm_num
    · have e := sum_le_sum (s:=I) (fun i h => (hd i h).2.2.2.2.2 A (by omega))
      rw [← mul_sum,sum_const,hn,nsmul_eq_mul] at e
      norm_num at e
      linarith
  have hb : spend I D ≤ 203 := by
    have hc (i : ℕ) (h : i ∈ I) : demand (D i) 1 ≤ 29 := by
      have b := (hd i h).2.2.1
      have he : ((D i).sets.card:ℚ) ≤ 6 := by exact_mod_cast b
      rw [fee,(hd i h).2.1,sum_congr rfl (g:=fun _ => (2:ℚ)^2)
        (fun B hB => by rw [(hd i h).2.2.2.1 B hB]),sum_const,nsmul_eq_mul]
      push_cast
      linarith
    have e := sum_le_sum (s:=I) hc
    norm_num [sum_const,hn] at e
    exact e
  have hs : signal I D = 21 := by
    unfold signal
    rw [sum_congr rfl (g:=fun _ => (3:ℚ)) (fun i h => by norm_num [(hd i h).2.1])]
    norm_num [hn]
  have e := global_estimate N j I D (fun i h => (hd i h).2.2.2.2.1) ha w hw (3/29)
  rw [hs] at e
  linarith

theorem scarce (N j : ℕ) (w : ℕ →₀ ℚ) (hw : allowed N w)
    (he : energy N (activeRows N j) w < 2) : (candidates N j).card ≤ 6 := by
  by_contra! h
  linarith [seven N j h w hw]

theorem seven_uniform (j K : ℕ) (hj : 3 ≤ j)
    (supply : ∀ m : ℕ, 2 < m → K ≤ 2*m → j^3 < 2*m → 4 ∣ 2*m →
      Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) → shortFalls m j →
      7 ≤ (candidates (2*m) j).card) : ¬ Prepared := by
  rw [jointReduction]
  intro g
  obtain ⟨m,hm,hk,hn,h4,hs,hg,hf,hr⟩ := g j hj K
  have hc := supply m hm hk hn h4 hs hg hf
  apply (obstruction_iff (2*m) j (by omega)).mp _ hr
  exact (complete _ _ (by omega)).mpr fun w hw => by linarith [seven _ _ hc w hw]

end Xinghan.Marker
