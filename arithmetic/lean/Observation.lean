import Mathlib
import Conjectures.Goldbach.Hpi18vPatternDegree

namespace Xinghan

/-- Total number of input occurrences across all nonempty subsets. -/
theorem expense (I : Finset ℕ) :
    (∑ B ∈ I.powerset.erase ∅, B.card) = I.card * 2^(I.card-1) := by
  have hall : (∑ B ∈ I.powerset.erase ∅, B.card) = ∑ B ∈ I.powerset, B.card := by
    simpa using Finset.sum_erase_add I.powerset Finset.card
      (show (∅ : Finset ℕ) ∈ I.powerset by simp)
  rw [hall]
  clear hall
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have hadd : (∑ B ∈ I.powerset, (insert a B).card) =
        ∑ B ∈ I.powerset, (B.card + 1) := by
      refine Finset.sum_congr rfl ?_
      intro B hB
      exact Finset.card_insert_of_notMem (fun h => ha (Finset.mem_powerset.mp hB h))
    rw [Finset.sum_powerset_insert ha Finset.card, hadd, Finset.sum_add_distrib, ih,
      Finset.card_insert_of_notMem ha, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_powerset, Nat.add_sub_cancel]
    cases I.card with
    | zero => simp
    | succ k =>
      rw [Nat.succ_sub_one, pow_succ]
      ring

/-- The distinct inputs used by at least one query are exactly the original ones. -/
theorem reuse (I : Finset ℕ) : (I.powerset.erase ∅).biUnion id = I := by
  ext i
  constructor
  · intro hi
    obtain ⟨B, hB, hiB⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_powerset.mp (Finset.mem_erase.mp hB).2 hiB
  · intro hi
    exact Finset.mem_biUnion.mpr ⟨{i}, by simp [hi], by simp⟩

/-- There is one query for each nonempty subset. -/
theorem queryCount (I : Finset ℕ) :
    (I.powerset.erase ∅).card = 2^I.card - 1 := by
  rw [Finset.card_erase_of_mem (by simp), Finset.card_powerset]

end Xinghan

namespace Xinghan

private theorem parityCancel (B C : Finset ℕ) (hc : C ⊆ B) (hne : C ≠ B) :
    ∑ A ∈ B.powerset.filter (fun A => C ⊆ A), (-1 : ℚ)^A.card = 0 := by
  obtain ⟨x, hx, hxC⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hc, hne⟩)
  rw [Finset.sum_filter, ← Finset.insert_erase hx,
      Finset.sum_powerset_insert (Finset.notMem_erase x B), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun A hA => ?_
  have hxA : x ∉ A := fun h => Finset.notMem_erase x B (Finset.mem_powerset.mp hA h)
  have hiff : C ⊆ insert x A ↔ C ⊆ A := by
    constructor
    · intro h y hy
      exact (Finset.mem_insert.mp (h hy)).resolve_left fun he => hxC (he ▸ hy)
    · exact fun h => h.trans (Finset.subset_insert _ _)
  by_cases h : C ⊆ A <;> simp [hiff, h, Finset.card_insert_of_notMem hxA, pow_succ]

def obs (P : Finset (Finset ℕ)) (u : Finset ℕ → ℚ) (B : Finset ℕ) : ℚ :=
  ∑ A ∈ P.filter (fun A => B ⊆ A), u A

theorem hideQuery (I B : Finset ℕ) (hb : B ⊆ I) (hne : B.Nonempty) :
    ∃ u v : Finset ℕ → ℚ, (∀ A, 0 ≤ u A ∧ 0 ≤ v A) ∧ u B ≠ v B ∧
      obs I.powerset u ∅ = obs I.powerset v ∅ ∧
      (∀ C, C ≠ B → obs I.powerset u C = obs I.powerset v C) := by
  let u : Finset ℕ → ℚ := fun A => 1 + if A ⊆ B then (-1 : ℚ)^A.card else 0
  let v : Finset ℕ → ℚ := fun _ => 1
  have heq (C : Finset ℕ) (hneCB : C ≠ B) :
      obs I.powerset u C = obs I.powerset v C := by
    have hset : (I.powerset.filter (fun A => C ⊆ A)).filter (fun A => A ⊆ B) =
        B.powerset.filter (fun A => C ⊆ A) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hb, h.2⟩, h.1⟩⟩
    have hzero : ∑ A ∈ B.powerset.filter (fun A => C ⊆ A), (-1 : ℚ)^A.card = 0 := by
      by_cases hc : C ⊆ B
      · exact parityCancel B C hc hneCB
      · refine Finset.sum_eq_zero fun A hA => ?_
        obtain ⟨hAB, hCA⟩ := Finset.mem_filter.mp hA
        exact (hc (hCA.trans (Finset.mem_powerset.mp hAB))).elim
    unfold obs u v
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, hset, hzero, add_zero]
  refine ⟨u, v, ?_, ?_, heq ∅ hne.ne_empty.symm, heq⟩
  · intro A
    rcases neg_one_pow_eq_or (R := ℚ) A.card with h | h <;>
      by_cases ha : A ⊆ B <;> norm_num [u, v, ha, h]
  · simp [u, v]

end Xinghan

namespace Xinghan

/-- Nonempty low-order queries; total mass is supplied separately. -/
def queries (I : Finset ℕ) (n : ℕ) : Finset (Finset ℕ) :=
  I.powerset.filter fun B => B.Nonempty ∧ B.card ≤ Nat.log 2 n

theorem restrictQueries (I A : Finset ℕ) (n : ℕ) (ha : A ⊆ I) :
    (queries I n).filter (fun B => B ⊆ A) = queries A n := by
  ext B
  simp only [queries, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans ha,h.2⟩,h.1⟩⟩

/-- The coefficient table is independent of the histogram. -/
theorem observable (I : Finset ℕ) (P : Finset (Finset ℕ)) (hp : ∅ ∈ P)
    (hs : ∀ A ∈ P, A ⊆ I) (f : Finset ℕ → ℚ) :
    ∃ c : Finset ℕ → ℚ, ∀ u : Finset ℕ → ℚ,
      (∑ A ∈ P, u A * f A) = obs P u ∅ * f ∅ +
        ∑ B ∈ queries I P.card, obs P u B * c B := by
  obtain ⟨c,hc⟩ := Conjectures.Goldbach.Hpi18vPatternDegree I P hp hs
    (fun A => f A - f ∅) (sub_self _)
  refine ⟨c, fun u => ?_⟩
  have h0 : obs P u ∅ = ∑ A ∈ P, u A := by simp [obs]
  rw [h0, Finset.sum_mul, ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  calc
    _ = ∑ A ∈ P, ∑ B ∈ queries I P.card,
          if B ⊆ A then u A * c B else 0 := by
      refine Finset.sum_congr rfl fun A ha => ?_
      rw [← mul_sub, hc A ha, ← Finset.sum_filter, restrictQueries I A _ (hs A ha)]
      exact Finset.mul_sum _ _ _
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [← Finset.sum_filter, obs, Finset.sum_mul]

theorem sparseRecover (I : Finset ℕ) (P : Finset (Finset ℕ)) (hp : ∅ ∈ P)
    (hs : ∀ A ∈ P, A ⊆ I) (u v : Finset ℕ → ℚ)
    (ht : obs P u ∅ = obs P v ∅)
    (hq : ∀ B ∈ queries I P.card, obs P u B = obs P v B) :
    ∀ A ∈ P, u A = v A := by
  intro A ha
  obtain ⟨c,hc⟩ := observable I P hp hs (fun X => if X = A then 1 else 0)
  have h := hc u
  rw [ht, Finset.sum_congr rfl (fun B hb => congrArg (· * c B) (hq B hb)), ← hc v] at h
  simpa [ha] using h

/-- A readout separates nonnegative rational histograms of known total mass. -/
def separates (P Q : Finset (Finset ℕ)) : Prop :=
  ∀ u v : Finset ℕ → ℚ, (∀ A, 0 ≤ u A ∧ 0 ≤ v A) →
    obs P u ∅ = obs P v ∅ → (∀ B ∈ Q, obs P u B = obs P v B) →
    ∀ A ∈ P, u A = v A

theorem fullCriterion (I : Finset ℕ) (Q : Finset (Finset ℕ)) :
    separates I.powerset Q ↔ I.powerset.erase ∅ ⊆ Q := by
  constructor
  · intro h B hb
    obtain ⟨hne, hB⟩ := Finset.mem_erase.mp hb
    obtain ⟨u,v,hpos,hne',ht,hh⟩ := hideQuery I B (Finset.mem_powerset.mp hB)
      (Finset.nonempty_iff_ne_empty.mpr hne)
    by_contra hn
    exact hne' (h u v hpos ht (fun C hc => hh C (by rintro rfl; contradiction)) B hB)
  · intro h u v _ ht hq
    refine sparseRecover I I.powerset (by simp) (fun A ha => Finset.mem_powerset.mp ha)
      u v ht ?_
    intro B hb
    obtain ⟨hB,hne,_⟩ := Finset.mem_filter.mp hb
    exact hq B (h (Finset.mem_erase.mpr ⟨hne.ne_empty,hB⟩))

theorem fullCosts (I : Finset ℕ) (Q : Finset (Finset ℕ)) (h : separates I.powerset Q) :
    2^I.card - 1 ≤ Q.card ∧ I.card * 2^(I.card-1) ≤ ∑ B ∈ Q, B.card ∧
    I ⊆ Q.biUnion id := by
  have hs := (fullCriterion I Q).mp h
  refine ⟨(queryCount I).symm.le.trans (Finset.card_le_card hs),
    (expense I).symm.le.trans (Finset.sum_le_sum_of_subset hs), ?_⟩
  intro i hi
  obtain ⟨B,hb,hi⟩ := Finset.mem_biUnion.mp (show i ∈ (I.powerset.erase ∅).biUnion id from
    by rwa [reuse])
  exact Finset.mem_biUnion.mpr ⟨B,hs hb,hi⟩

end Xinghan

