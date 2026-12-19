import AllRows

namespace Xinghan.InfiniteRows
open Finset
open scoped Classical

variable {α : Type}
namespace Game

variable (G : Game α) (f : ℕ → α) (n i : ℕ)

theorem update (a : α) :
    G.pressure (Function.update f n a) (n+1) i =
    (G.weight (n+1) i + (if G.hitsRow n i a then G.weight (n+1) i else 0)) *
      2^(G.visited f n i).card := by
  have d : (range n).filter (fun j => G.hitsRow j i (Function.update f n a j)) =
      G.visited f n i := by
    ext j
    simp only [visited,mem_filter,mem_range]
    exact and_congr_right fun h => by rw [Function.update_of_ne h.ne]
  have e : n ∉ G.visited f n i := by simp [visited]
  unfold pressure
  unfold visited
  rw [range_add_one,filter_insert,d,Function.update_self]
  by_cases z : G.hitsRow n i a
  · simp only [z,↓reduceIte,card_insert_of_notMem e,pow_succ]
    unfold visited
    ring
  simp only [z,↓reduceIte,add_zero]
  rfl

theorem average (b : Budget n (G.pressure f n)) (d : n < i) :
    ∑ a ∈ G.available f n, G.pressure (Function.update f n a) (n+1) i ≤
      ((G.available f n).card:ℝ) * G.pressure f n i := by
  simp_rw [G.update f n i]
  rw [←sum_mul,sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ←add_mul,pressure,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact shrink (G.pos n) (G.remains f n b)
    (card_le_card (filter_subset_filter _ (sdiff_subset : G.available f n ⊆ G.pool n)))
    (G.nn _ _) (by
      unfold hitsRow
      convert G.step n i d using 1
      congr)

theorem next_move (b : Budget n (G.pressure f n)) :
    ∃ a ∈ G.available f n, Budget (n+1)
      (G.pressure (Function.update f n a) (n+1)) :=
  infinite_choice _ (card_pos.mp ((G.pos n).trans_le (G.remains f n b))) b
    (fun a j => G.nonnegative (Function.update f n a) (n+1) j)
    (fun j h => G.average f n j b h)

variable [Inhabited α]

abbrev Position (j : ℕ) := {F : ℕ → α // Budget j (G.pressure F j)}

noncomputable def beginAt : G.Position 0 :=
  ⟨fun _ => default,by
    intro S d
    simpa [pressure,visited] using G.start S d⟩

noncomputable def extend {j : ℕ} (s : G.Position j) : G.Position (j+1) :=
  ⟨Function.update s.val j (G.next_move s.val j s.property).choose,
    (G.next_move s.val j s.property).choose_spec.2⟩

noncomputable def state : ∀ j, G.Position j
  | 0 => G.beginAt
  | j+1 => G.extend (state j)

noncomputable def chooseToken (j : ℕ) := (G.state (j+1)).val j

theorem selected (j : ℕ) :
    G.chooseToken j ∈ G.available (G.state j).val j := by
  unfold chooseToken
  rw [state,extend]
  simp only [Function.update_self]
  exact (G.next_move (G.state j).val j (G.state j).property).choose_spec.1

theorem agree {j k : ℕ} (d : j < k) : (G.state k).val j = G.chooseToken j := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases l : j=k
    · subst k; rfl
    rw [state,extend]
    simp only [Function.update_of_ne l]
    exact ih (by omega)

/-- A single sequence, simultaneously valid at every future horizon. -/
theorem schedule : ∃ F : ℕ → α, (∀ j, F j ∈ G.pool j) ∧
    ∀ j k, j < k → F j ≠ F k ∧ ¬G.clash j (F j) k (F k) := by
  refine ⟨G.chooseToken,fun j => (G.use _ _ (G.selected j)).1,?_⟩
  intro j k d
  have h := (G.use _ _ (G.selected k)).2 j d
  rw [G.agree d] at h
  exact h

end Game
end Xinghan.InfiniteRows

