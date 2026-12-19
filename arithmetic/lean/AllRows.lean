import AllBudget

namespace Xinghan.InfiniteRows
open Finset
open scoped Classical

/-- One token assigned per stage. A hit can block at most four tokens
in a later row. The weight is fixed before any choices are made. -/
structure Game (α : Type) where
  pool : ℕ → Finset α
  clash : ℕ → α → ℕ → α → Prop
  cost : ℕ → ℕ
  bound : ℕ → ℕ
  weight : ℕ → ℕ → ℝ
  pos : ∀ n, 0 < cost n
  size : ∀ n, n + 4 * bound n + cost n ≤ (pool n).card
  hits : ∀ n a i, ((pool i).filter (clash n a i)).card ≤ 4
  nn : ∀ n i, 0 ≤ weight n i
  start : Budget 0 (weight 0)
  diag : ∀ n, 1 < weight n n * 2^(bound n)
  step : ∀ n i, n < i →
    ((cost n : ℝ) + (((pool n).filter fun a =>
      ∃ b ∈ pool i, clash n a i b).card:ℝ)) * weight (n+1) i ≤
        (cost n : ℝ) * weight n i

variable {α : Type}
namespace Game

variable (G : Game α) (f : ℕ → α) (n i : ℕ)

def hitsRow (a : α) := ∃ b ∈ G.pool i, G.clash n a i b

noncomputable def visited :=
  (range n).filter fun j => G.hitsRow j i (f j)
noncomputable def pressure :=
  G.weight n i * 2^(G.visited f n i).card

noncomputable def taken :=
  (range n).image f ∪ (G.visited f n n).biUnion
    (fun j => (G.pool n).filter (G.clash j (f j) n))
noncomputable def available := G.pool n \ G.taken f n

theorem nonnegative : 0 ≤ G.pressure f n i :=
  mul_nonneg (G.nn _ _) (by positivity)

theorem visit_small (b : Budget n (G.pressure f n)) :
    (G.visited f n n).card ≤ G.bound n := by
  by_contra! h
  have t := G.diag n
  exact t.not_ge (le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h.le) (G.nn n n)) (budget_one b))

theorem remains (b : Budget n (G.pressure f n)) :
    G.cost n ≤ (G.available f n).card := by
  have u : (G.taken f n).card ≤ n + 4*G.bound n := by
    unfold taken
    refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (card_range n).le) ?_)
    apply card_biUnion_le.trans
    have k := sum_le_sum (s:=G.visited f n n) (fun j _ => G.hits j (f j) n)
    rw [sum_const,smul_eq_mul,mul_comm] at k
    exact k.trans (Nat.mul_le_mul_left 4 (G.visit_small f n b))
  have j : (G.pool n).card ≤ (G.available f n).card + (G.taken f n).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro y hy
    by_cases t : y ∈ G.taken f n
    · exact mem_union_right _ t
    exact mem_union_left _ (mem_sdiff.mpr ⟨hy,t⟩)
  have := G.size n
  omega

theorem use {a : α} (k : a ∈ G.available f n) :
    a ∈ G.pool n ∧ ∀ j < n, f j ≠ a ∧ ¬G.clash j (f j) n a := by
  obtain ⟨u,v⟩ := mem_sdiff.mp k
  refine ⟨u,fun j l => ⟨?_,?_⟩⟩
  · exact fun t => v (mem_union_left _ (mem_image.mpr ⟨j,mem_range.mpr l,t⟩))
  intro h
  apply v
  exact mem_union_right _ (mem_biUnion.mpr ⟨j,
    mem_filter.mpr ⟨mem_range.mpr l,a,u,h⟩,mem_filter.mpr ⟨u,h⟩⟩)

end Game
end Xinghan.InfiniteRows

