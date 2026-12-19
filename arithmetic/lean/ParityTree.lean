import Mathlib

namespace Xinghan.ProbeTree
open Finset

abbrev Edges := Finset (ℕ × ℕ)
def Covers (E : Edges) (S : Finset ℕ) := ∀ e ∈ E, e.1 ∈ S ∨ e.2 ∈ S
def Apart (A : Finset ℕ) (E : Edges) := ∀ e ∈ E, e.1 ∉ A ∧ e.2 ∉ A

/-- Correct binary decision trees of height at most k. -/
inductive Solves : ℕ → Finset ℕ → Edges → Prop where
  | left (k A) : Solves k A ∅
  | right (k E) : Solves k ∅ E
  | query {k : ℕ} {A : Finset ℕ} {E : Edges} (q : ℕ)
      (yes : Solves k (A.filter (· = q)) (E.filter fun e => e.1 = q ∨ e.2 = q))
      (no : Solves k (A.filter (· ≠ q)) (E.filter fun e => e.1 ≠ q ∧ e.2 ≠ q)) :
      Solves (k+1) A E

variable {A S : Finset ℕ} {E : Edges} {k : ℕ}

theorem lower (h : Solves k A E) :
    ∃ S : Finset ℕ, S.card ≤ k ∧ (A ⊆ S ∨ Covers E S) := by
  induction h with
  | left k A => exact ⟨∅,by simp,Or.inr (by simp [Covers])⟩
  | right k E => exact ⟨∅,by simp,Or.inl (by simp)⟩
  | @query k A E q _ _ _ ih =>
    obtain ⟨S,hs,hu⟩ := ih
    refine ⟨insert q S,(card_insert_le _ _).trans (by omega),?_⟩
    rcases hu with ha|he
    · left
      intro x hx
      by_cases h : x=q
      · simp [h]
      · exact mem_insert_of_mem (ha (mem_filter.mpr ⟨hx,h⟩))
    right
    intro e he'
    by_cases h₁ : e.1=q
    · simp [h₁]
    by_cases h₂ : e.2=q
    · simp [h₂]
    simpa [h₁,h₂] using he e (mem_filter.mpr ⟨he',h₁,h₂⟩)

theorem upper (hs : S.card ≤ k) (hap : Apart A E) (hu : A ⊆ S ∨ Covers E S) :
    Solves k A E := by
  induction S using Finset.induction_on generalizing A E k with
  | empty =>
    rcases hu with ha|he
    · have : A = ∅ := by simpa using ha
      rw [this]
      exact .right _ _
    · have hz : E = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e h
        simpa using he e h
      rw [hz]
      exact .left _ _
  | @insert q S hq ih =>
    rw [card_insert_of_notMem hq] at hs
    cases k with
    | zero => omega
    | succ k =>
      apply Solves.query q
      · by_cases hm : q ∈ A
        · have hz : (E.filter fun e => e.1 = q ∨ e.2 = q) = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro e he
            obtain ⟨he,h⟩ := mem_filter.mp he
            obtain ⟨hl,hr⟩ := hap e he
            rcases h with h|h
            · exact hl (h.symm ▸ hm)
            · exact hr (h.symm ▸ hm)
          rw [hz]
          exact .left _ _
        · have hz : A.filter (· = q) = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro x hx
            obtain ⟨hmx,heq⟩ := mem_filter.mp hx
            exact hm (heq ▸ hmx)
          rw [hz]
          exact .right _ _
      · apply ih (by omega)
        · intro e he
          obtain ⟨h₁,h₂⟩ := hap e (mem_filter.mp he).1
          exact ⟨fun h => h₁ (mem_filter.mp h).1,fun h => h₂ (mem_filter.mp h).1⟩
        · rcases hu with ha|he
          · left
            intro x hx
            obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
            exact (mem_insert.mp (ha h₁)).resolve_left h₂
          right
          intro e hz
          obtain ⟨hm,h₁,h₂⟩ := mem_filter.mp hz
          simpa [h₁,h₂] using he e hm

theorem exact_depth (hap : Apart A E) :
    Solves k A E ↔ A.card ≤ k ∨ ∃ S : Finset ℕ, S.card ≤ k ∧ Covers E S := by
  constructor
  · intro h
    obtain ⟨S,hs,ha|he⟩ := lower h
    · exact Or.inl ((card_le_card ha).trans hs)
    · exact Or.inr ⟨S,hs,he⟩
  · rintro (h|⟨S,hs,he⟩)
    · exact upper h hap (Or.inl (by exact subset_rfl))
    · exact upper hs hap (Or.inr he)

end Xinghan.ProbeTree
