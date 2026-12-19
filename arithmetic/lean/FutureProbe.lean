import Mathlib

namespace Xinghan.Future
open Finset
variable {α : Type*} [DecidableEq α]

/-- The current answer is parity of the number of occupied labels.
One future unit is merged by union. None signals budget exhaustion. -/
def reply (ok : Finset α → Bool) (s : Finset α) (p : α) : Option ℕ :=
  if ok (insert p s) then some ((insert p s).card % 2) else none

theorem recovers (ok : Finset α → Bool) (s : Finset α) (hs : ok s = true) (p : α) :
    reply ok s p = some (s.card % 2) ↔ p ∈ s := by
  by_cases h : p ∈ s
  · simp [reply,insert_eq_of_mem h,hs,h]
  · simp only [reply,card_insert_of_notMem h]
    split <;> simp [h]
    omega

theorem separates (ok : Finset α → Bool) {s t : Finset α}
    (hs : ok s = true) (ht : ok t = true)
    (h : s.card % 2 = t.card % 2) (e : ∀ p, reply ok s p = reply ok t p) :
    s = t := by
  ext p
  rw [← recovers ok s hs p, ← recovers ok t ht p,e p,h]

/-- An exact state storing the current answer and any one-step continuation
must represent every possible initial set separately. -/
theorem storage (ok : Finset α → Bool) (D : Finset (Finset α))
    (valid : ∀ s ∈ D, ok s = true) (k : ℕ)
    (enc : Finset α → Fin k → Bool)
    (now : (Fin k → Bool) → ℕ) (later : (Fin k → Bool) → α → Option ℕ)
    (hn : ∀ s ∈ D, now (enc s) = s.card % 2)
    (hl : ∀ s ∈ D, ∀ p, later (enc s) p = reply ok s p) :
    D.card ≤ 2^k := by
  have hi : Set.InjOn enc D := by
    intro s hs t ht h
    refine separates ok (valid s hs) (valid t ht) ?_ ?_
    · rw [← hn s hs, ← hn t ht,h]
    · intro p
      rw [← hl s hs p,← hl t ht p,h]
  have hh := Finset.card_le_card (Finset.subset_univ (D.image enc))
  simpa only [card_image_of_injOn hi,card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool] using hh

/-- Only probes from P are needed when they separate the candidate profiles.
The decoder has no obligations on illegal probes. -/
theorem common (P s t : Finset α) (h : s.card % 2 = t.card % 2)
    (e : ∀ p ∈ P, (insert p s).card % 2 = (insert p t).card % 2) :
    s ∩ P = t ∩ P := by
  ext p
  simp only [mem_inter]
  by_cases hp : p ∈ P
  · have he := e p hp
    by_cases hs : p ∈ s <;> by_cases ht : p ∈ t
    · simp [hs,ht]
    · rw [insert_eq_of_mem hs,card_insert_of_notMem ht] at he
      omega
    · rw [insert_eq_of_mem ht,card_insert_of_notMem hs] at he
      omega
    · simp [hs,ht]
  · simp [hp]

/-- With no overflow observation even all common legal probes may miss a difference. -/
theorem blind (α : Type*) [DecidableEq α] (x y : α) (h : x ≠ y) :
    ({x} : Finset α) ≠ {y} ∧ ({x} : Finset α).card % 2 = ({y} : Finset α).card % 2 ∧
    ∀ p : α, (insert p ({x} : Finset α)).card ≤ 1 →
        (insert p ({y} : Finset α)).card ≤ 1 →
        (insert p ({x} : Finset α)).card % 2 = (insert p ({y} : Finset α)).card % 2 := by
  refine ⟨by simpa using h,by simp,?_⟩
  intro p hx hy
  have h1 := card_pos.mpr (insert_nonempty p ({x} : Finset α))
  have h2 := card_pos.mpr (insert_nonempty p ({y} : Finset α))
  omega


/-- At the frontier the whole family can be tested inside the common budget. -/
theorem inside (P : Finset α) (D : Finset (Finset α))
    (within : ∀ s ∈ D, s ⊆ P) (k : ℕ) (enc : Finset α → Fin k → Bool)
    (now : (Fin k → Bool) → ℕ) (later : (Fin k → Bool) → α → ℕ)
    (hn : ∀ s ∈ D, now (enc s) = s.card % 2)
    (hl : ∀ s ∈ D, ∀ p ∈ P, later (enc s) p = (insert p s).card % 2) :
    D.card ≤ 2^k := by
  have hi : Set.InjOn enc D := by
    intro s hs t ht h
    have j := common P s t (by rw [← hn s hs,← hn t ht,h]) (by
      intro p hp
      rw [← hl s hs p hp,← hl t ht p hp,h])
    rwa [inter_eq_left.mpr (within s hs),inter_eq_left.mpr (within t ht)] at j
  have hh := Finset.card_le_card (Finset.subset_univ (D.image enc))
  simpa only [card_image_of_injOn hi,card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool] using hh

/-- A saturated family of large labels. Any continuation shared by two
histories can use only large labels already present in both histories. -/
theorem saturated (s t u large : Finset α) (hs : s ⊆ large) (ht : t ⊆ large)
    (same : s.card = t.card) (legal_s : u ∩ large ⊆ s) (legal_t : u ∩ large ⊆ t) :
    (s ∪ u).card = (t ∪ u).card := by
  have e : s ∩ u = t ∩ u := by
    ext p
    simp only [mem_inter]
    exact ⟨fun h => ⟨legal_t (mem_inter.mpr ⟨h.2,hs h.1⟩),h.2⟩,
           fun h => ⟨legal_s (mem_inter.mpr ⟨h.2,ht h.1⟩),h.2⟩⟩
  have a := card_union_add_card_inter s u
  have b := card_union_add_card_inter t u
  rw [e,same] at a
  omega

end Xinghan.Future
