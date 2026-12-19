import BlueCap

namespace Xinghan.Blue.Four
open Finset Parity

abbrev Choices := Finset (Fin 8 → ℕ)

def sparse (N j : ℕ) (U : Choices) (i : Fin 27) :=
  U.filter fun x => ((samples N j x i).card : ℤ) < 118*|sign i|

def deficit (N j : ℕ) : Prop :=
  ∀ U : Choices, (∀ x ∈ U, fits N x) →
    ∃ i : Fin 27, U.card ≤ 27 * (sparse N j U i).card

theorem pigeon {N j : ℕ} {U : Choices}
    (h : ∀ x ∈ U, ¬ enough N j x) :
    ∃ i : Fin 27, U.card ≤ 27 * (sparse N j U i).card := by
  have hx : U ⊆ univ.biUnion (sparse N j U) := by
    intro x e
    have g := h x e
    unfold enough at g
    push Not at g
    obtain ⟨i,hi⟩ := g
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨e,hi⟩⟩
  have hu := (card_le_card hx).trans (card_biUnion_le)
  obtain ⟨i,_,hi⟩ := exists_max_image (univ : Finset (Fin 27))
    (fun k => (sparse N j U k).card) univ_nonempty
  refine ⟨i,hu.trans ?_⟩
  simpa using (sum_le_sum hi)

theorem bad_of_light {N j : ℕ} {w : ℕ →₀ ℚ} (hn : 0 < N)
    (hw : allowed N w) (he : energy N (activeRows N j) w < 2) : deficit N j := by
  intro U h
  exact pigeon (fun x hx e => he.not_ge (cap_energy hn (cap (h x hx) e) w hw))

theorem forced {N j : ℕ} (hn : 0 < N) (hs : ratioSafe N j) :
    deficit N j := by
  intro U h
  apply pigeon
  intro x hx e
  exact (obstruction_iff N j hn).mp
    ((complete N j hn).mpr (cap_energy hn (cap (h x hx) e))) hs

/-- The quantifiers are those of the frozen statement. Every hypothetical
witness can be required to have a macroscopic deficit for every family. -/
theorem forced_sequence (h : Prepared) :
    ∀ j : ℕ, 3 ≤ j → ∀ K : ℕ,
    ∃ m : ℕ, 2 < m ∧ K ≤ 2*m ∧ j^3 < 2*m ∧ 4 ∣ 2*m ∧
       Real.exp 10 < ((2*m:ℕ):ℝ) ∧ LocalGRH (2*m) ∧ shortFalls m j ∧
       deficit (2*m) j := by
  rw [jointReduction] at h
  intro j hj K
  obtain ⟨m,hm,hk,hn,h4,hsize,hg,hf,hr⟩ := h j hj K
  exact ⟨m,hm,hk,hn,h4,hsize,hg,hf,forced (by omega) hr⟩

theorem uniform_deficit (j K : ℕ) (hj : 3 ≤ j)
    (h : ∀ m : ℕ, 2 < m → K ≤ 2*m → j^3 < 2*m → 4 ∣ 2*m →
       Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) → shortFalls m j →
       ∃ U : Choices, (∀ x ∈ U, fits (2*m) x) ∧
          ∀ i, 27 * (sparse (2*m) j U i).card < U.card) : ¬ Prepared := by
  intro p
  obtain ⟨m,hm,hk,hn,h4,hsize,hg,hf,hd⟩ := forced_sequence p j hj K
  obtain ⟨U,hu,he⟩ := h m hm hk hn h4 hsize hg hf
  obtain ⟨i,hi⟩ := hd U hu
  exact (he i).not_ge hi

end Xinghan.Blue.Four
