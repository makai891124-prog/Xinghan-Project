import Mathlib
open Finset
namespace Xinghan.ParityPath
variable {α : Type} [DecidableEq α] {ι : Type} {U S : Finset α}
  {I : Finset ι} {B : ι → Finset α}

/-- On a deterministic run at S, agreement along that run suffices.
Other inputs need not use the same probes. -/
def Resolves (U S : Finset α) (I : Finset ι) (B : ι → Finset α) : Prop :=
  ∀ T ⊆ U, (∀ j ∈ I, B j ⊆ S ↔ B j ⊆ T) → S.card % 2 = T.card % 2

theorem touches (h : Resolves U S I B) (sub : S ⊆ U) {a : α} (ha : a ∈ U) :
    ∃ j ∈ I, a ∈ B j := by
  by_contra! e
  by_cases u : a ∈ S
  · have eq := h (S.erase a) ((erase_subset _ _).trans sub) (fun j hj => by
      constructor
      · intro k b hb
        exact mem_erase.mpr ⟨fun f => e j hj (f ▸ hb),k hb⟩
      · exact fun k => k.trans (erase_subset _ _))
    rw [card_erase_of_mem u] at eq
    have := card_pos.mpr (show S.Nonempty from ⟨_,u⟩)
    omega
  have eq := h (insert a S) (insert_subset ha sub) (fun j hj => by
    constructor
    · exact fun k => k.trans (subset_insert _ _)
    · exact fun k b hb => (mem_insert.mp (k hb)).resolve_left (fun f => e j hj (f ▸ hb)))
  rw [card_insert_of_notMem u] at eq
  omega

theorem empty_path (h : Resolves U ∅ I B) {a : α} (ha : a ∈ U) :
    ∃ j ∈ I, B j = {a} := by
  by_contra! e
  have eq := h {a} (singleton_subset_iff.mpr ha) (fun j hj => by
    constructor
    · exact fun k => k.trans (empty_subset _)
    · intro k b hb
      have f : b = a := mem_singleton.mp (k hb)
      exact (e j hj (Subset.antisymm k (singleton_subset_iff.mpr (f ▸ hb)))).elim)
  simp at eq

theorem depth (h : Resolves U ∅ I B) : U.card ≤ I.card := by
  classical
  have sub : U.image (fun a => ({a} : Finset α)) ⊆ I.image B := by
    intro A hA
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hA
    exact mem_image.mpr (empty_path h ha)
  have k := card_le_card sub
  rw [card_image_of_injective _ (show Function.Injective (fun a : α => ({a} : Finset α)) by
    intro a b f;simpa using f)] at k
  exact k.trans card_image_le

theorem fee (h : Resolves U S I B) (sub : S ⊆ U) (c : α → ℝ) (hc : ∀ a, 0 ≤ c a) :
    ∑ a ∈ U, c a ≤ ∑ j ∈ I, ∑ a ∈ B j, c a := by
  classical
  have pay (a) (ha : a ∈ U) :
      c a ≤ ∑ j ∈ I, if a ∈ B j then c a else 0 := by
    obtain ⟨j,hj,hb⟩ := touches h sub ha
    apply le_trans _ (single_le_sum (f := fun j => if a ∈ B j then c a else 0)
      (fun _ _ => by split <;> simp [hc]) hj)
    simp [hb]
  apply (sum_le_sum pay).trans
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) (fun a _ _ => hc a)

theorem optimal (sub : S ⊆ U) : Resolves U S U (fun a => {a}) := by
  intro T hT k
  have eq : S = T := by
    ext a
    by_cases ha : a ∈ U
    · simpa using k a ha
    exact iff_of_false (fun s => ha (sub s)) (fun t => ha (hT t))
  rw [eq]
end Xinghan.ParityPath
