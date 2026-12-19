import RequiredFace
namespace Xinghan.Packing
open Finset Twelve
set_option autoImplicit false

theorem full_row_bound {N : ℕ} (hn : 27 < N) (family : Finset (Finset ℕ))
    (e : ∀ I ∈ family, Evidence N I ∧ I.card = 12)
    (sep : ∀ I ∈ family, ∀ J ∈ family, I ≠ J → Disjoint I J) :
    family.card ≤ ((activeRows N 3).filter (top N)).card := by
  classical
  have h (I : Finset ℕ) : ∃ p : ℕ, I ∈ family → p ∈ I ∧ top N p := by
    by_cases hi : I ∈ family
    · obtain ⟨p,hp,t⟩ := needs_top hn (e I hi).1 (e I hi).2
      exact ⟨p,fun _ => ⟨hp,t⟩⟩
    exact ⟨0,fun q => (hi q).elim⟩
  choose x hx using h
  apply card_le_card_of_injOn x
  · intro I hi
    exact mem_filter.mpr ⟨(e I hi).1.1 (hx I hi).1, (hx I hi).2⟩
  intro I hi J hj eq
  by_contra ne
  exact disjoint_left.mp (sep I hi J hj ne) (hx I hi).1 (eq.symm ▸ (hx J hj).1)

variable {α : Type} [DecidableEq α]
def load (T : Finset α) (row : α → Fin 5 → ℕ) (i : Fin 5) (p : ℕ) : ℚ :=
  ((T.filter (fun x => row x i = p)).card : ℚ)

theorem selected (T M : Finset α) (row : α → Fin 5 → ℕ) (sub : M ⊆ T)
    (single : ∀ i : Fin 5, Set.InjOn (fun y => row y i) (↑M : Set α))
    (cover : ∀ x ∈ T, ∃ y ∈ M, ∃ i : Fin 5, row x i = row y i) :
    (T.card : ℚ)^2 ≤ 5*M.card*
      ∑ i : Fin 5, ∑ p ∈ T.image (fun x => row x i), load T row i p ^ 2 := by
  let J := (univ : Finset (Fin 5)) ×ˢ M
  let A := fun z : Fin 5 × α => T.filter (fun x => row x z.1 = row z.2 z.1)
  have inc : T ⊆ J.biUnion A := by
    intro x hx
    obtain ⟨y,hy,i,hi⟩ := cover x hx
    exact mem_biUnion.mpr ⟨(i,y),mem_product.mpr ⟨mem_univ _,hy⟩,mem_filter.mpr ⟨hx,hi⟩⟩
  have count := (card_le_card inc).trans (card_biUnion_le)
  let f := fun z : Fin 5 × α => load T row z.1 (row z.2 z.1)
  have c : (T.card:ℚ) ≤ ∑ z ∈ J, f z := by
    change (T.card:ℚ) ≤ ∑ z ∈ J, ((A z).card:ℚ)
    exact_mod_cast count
  have cs := sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℚ)) f
  simp only [one_mul, one_pow, sum_const,nsmul_eq_mul,mul_one] at cs
  have jc : (J.card:ℚ) = 5*(M.card:ℚ) := by simp [J]
  rw [jc] at cs
  refine (pow_le_pow_left₀ (by positivity) c 2).trans (cs.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show J = (univ : Finset (Fin 5)) ×ˢ M from rfl,sum_product]
  apply sum_le_sum
  intro i _
  change (∑ y ∈ M, load T row i (row y i)^2) ≤ _
  have h : M.image (fun x => row x i) ⊆ T.image (fun x => row x i) := image_mono _ sub
  have a := sum_le_sum_of_subset_of_nonneg (f:=fun p => load T row i p ^ 2) h
    (fun _ _ _ => sq_nonneg _)
  rw [sum_image (single i)] at a
  exact a

end Xinghan.Packing

