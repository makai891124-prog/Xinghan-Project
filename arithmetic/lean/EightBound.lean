import SmallDesign
import AxisStar

namespace Xinghan.EightBound
open Finset Xinghan.AxisStar

set_option maxHeartbeats 1800000
variable {ι : Type} [DecidableEq ι]

theorem few (I : Finset ι) (A : ι → Finset ℕ) (hits : ∀ i ∈ I, (A i).Nonempty) :
    ∃ S : Finset ℕ, (∀ i ∈ I, (S ∩ A i).Nonempty) ∧
      S.card + (I.filter fun i => 2 ≤ (S ∩ A i).card).card ≤ I.card := by
  classical
  let P := I.biUnion A
  let C := P.powerset.filter fun S => ∀ i ∈ I, (S ∩ A i).Nonempty
  have hn : C.Nonempty := by
    refine ⟨P,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),fun i hi => ?_⟩⟩
    obtain ⟨a,ha⟩ := hits i hi
    exact ⟨a,mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,hi,ha⟩,ha⟩⟩
  obtain ⟨S,hS,hmin⟩ := C.exists_min_image Finset.card hn
  obtain ⟨hP,hcov⟩ := mem_filter.mp hS
  refine ⟨S,hcov,?_⟩
  let B := I.filter fun i => 2 ≤ (S ∩ A i).card
  have uniq : ∀ p ∈ S, ∃ i ∈ I \ B, S ∩ A i = {p} := by
    intro p hp
    have absent : S.erase p ∉ C := by
      intro h
      have q := hmin (S.erase p) h
      rw [card_erase_of_mem hp] at q
      have := card_pos.mpr (show S.Nonempty from ⟨p,hp⟩)
      omega
    have e : ¬∀ i ∈ I, (S.erase p ∩ A i).Nonempty := by
      intro g
      exact absent (mem_filter.mpr ⟨mem_powerset.mpr
        (Subset.trans (erase_subset _ _) (mem_powerset.mp hP)),g⟩)
    push Not at e
    obtain ⟨i,hi,he⟩ := e
    have hsub : S ∩ A i ⊆ {p} := by
      intro a ha
      obtain ⟨hs,ht⟩ := mem_inter.mp ha
      rw [mem_singleton]
      by_contra g
      exact (not_nonempty_iff_eq_empty.mpr he) ⟨a,mem_inter.mpr ⟨mem_erase.mpr ⟨g,hs⟩,ht⟩⟩
    have hne := card_pos.mpr (hcov i hi)
    have eq := eq_of_subset_of_card_le hsub (by rw [card_singleton];omega)
    refine ⟨i,mem_sdiff.mpr ⟨hi,?_⟩,eq⟩
    intro h
    have bad := (mem_filter.mp h).2
    rw [eq,card_singleton] at bad
    omega
  have sub : S.image (fun p => ({p} : Finset ℕ)) ⊆
      (I \ B).image (fun i => S ∩ A i) := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr (uniq p hp)
  have num := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ (by intro a b g; simpa using g)] at num
  have hh := card_sdiff_add_card_eq_card (show B ⊆ I from filter_subset _ _)
  change S.card + B.card ≤ I.card
  omega

noncomputable def sample (N : ℕ) (S : Finset ℕ) (G : Finset (ℕ × ℕ)) (A : Finset ℕ) : ℝ :=
  1 - ((S ∩ A).card : ℝ)/2 + ((G ∩ links N (S ∩ A)).card : ℝ)/2

theorem trial (N : ℕ) (I : Finset ι) (A : ι → Finset ℕ)
    (n : I.card ≤ 8) (hits : ∀ i ∈ I, (A i).Nonempty)
    (pos : ∀ i ∈ I, ∀ p ∈ A i, 1 ≤ p) (pd : ∀ i ∈ I, (A i).prod id ≤ N) :
    ∃ (S : Finset ℕ) (G : Finset (ℕ × ℕ)), G ⊆ links N S ∧
      ∀ i ∈ I, |sample N S G (A i)| ≤ 1/2 := by
  obtain ⟨S,hS,hs⟩ := few I A hits
  let T := fun i => S ∩ A i
  let B := I.filter fun i => 2 ≤ (T i).card
  let E := fun i => links N (T i)
  have sz : ∀ i ∈ I, 0 < (T i).card ∧ (T i).card ≤ S.card :=
    fun i hi => ⟨card_pos.mpr (hS i hi),card_le_card inter_subset_left⟩
  have sub : B ⊆ I := filter_subset _ _
  have cap : ∀ i ∈ B, ∃ H ⊆ E i, H.card = (T i).card-3 ∧
      ∀ j ∈ B, (H ∩ E j).card ≤ (T j).card - 1 := by
    intro i hi
    have hp : T i ⊆ A i := inter_subset_right
    have qt : (T i).prod id ≤ N :=
      (prod_le_prod_of_subset_of_one_le hp (fun x hx _ => pos i (sub hi) x hx)).trans
        (pd i (sub hi))
    obtain ⟨H,he,hc,hh⟩ := star N (T i) (fun p h => pos i (sub hi) p (hp h)) qt (hS i (sub hi))
    exact ⟨H,he,hc,fun j _ => hh (T j)⟩
  have eq : ∀ i ∈ B, (T i).card = S.card → E i = links N S := by
    intro i _ h
    unfold E
    rw [eq_of_subset_of_card_le (show T i ⊆ S from inter_subset_left) h.ge]
  obtain ⟨G,ge,gu⟩ := SmallDesign.design B (links N S) E (fun i => (T i).card)
    S.card (hs.trans n)
    (fun i hi => ⟨(mem_filter.mp hi).2,(sz i (sub hi)).2⟩)
    (fun _ _ => mono _ inter_subset_left)
    (fun i _ h => (small (T := T i) N h.le).trans (by omega))
    eq (fun i hi => by
      obtain ⟨H,he,hc,_⟩ := cap i hi
      exact hc ▸ card_le_card he)
    (by
      rintro ⟨i,hi,hm⟩
      obtain ⟨H,he,hc,hh⟩ := cap i hi
      rw [eq i hi hm] at he
      rw [hm] at hc
      exact ⟨H,he,hc,hh⟩)
  refine ⟨S,G,ge,fun i hi => ?_⟩
  have mi := (sz i hi).1
  have h : (T i).card-3 ≤ (G ∩ E i).card ∧ (G ∩ E i).card ≤ (T i).card-1 := by
    by_cases g : 2 ≤ (T i).card
    · exact gu i (mem_filter.mpr ⟨hi,g⟩)
    have hu := (card_le_card (inter_subset_right (s₁ := G) (s₂ := E i))).trans
      (small (T := T i) N (by omega))
    omega
  have l : ((T i).card : ℝ) ≤ ((G ∩ E i).card : ℝ) + 3 := by exact_mod_cast (show
    (T i).card ≤ (G ∩ E i).card + 3 by omega)
  have u : ((G ∩ E i).card : ℝ) + 1 ≤ ((T i).card : ℝ) := by exact_mod_cast (show
    (G ∩ E i).card + 1 ≤ (T i).card by omega)
  change |1-((T i).card : ℝ)/2+((G ∩ E i).card : ℝ)/2| ≤ 1/2
  rw [abs_le]
  constructor <;> linarith

theorem seven (N : ℕ) (I : Finset ι) (A : ι → Finset ℕ)
    (n : I.card < 8) (hits : ∀ i ∈ I, (A i).Nonempty)
    (pos : ∀ i ∈ I, ∀ p ∈ A i, 1 ≤ p) (pd : ∀ i ∈ I, (A i).prod id ≤ N) :
    ∃ (S : Finset ℕ) (G : Finset (ℕ × ℕ)), G ⊆ links N S ∧
      ∑ i ∈ I, (sample N S G (A i))^2 < 2 := by
  obtain ⟨S,G,he,hf⟩ := trial N I A n.le hits pos pd
  refine ⟨S,G,he,lt_of_le_of_lt (b := ∑ _i ∈ I, (1/4:ℝ)) (sum_le_sum ?_) ?_⟩
  · intro i hi
    have := abs_le.mp (hf i hi)
    nlinarith
  · rw [sum_const,nsmul_eq_mul]
    have hs : (I.card : ℝ) < 8 := by exact_mod_cast n
    linarith
end Xinghan.EightBound
