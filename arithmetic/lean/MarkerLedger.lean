import MarkerPack

namespace Xinghan.Marker
open Parity Finset

def board (D : Design) : Finset Pattern :=
  insert D.base ((D.base.image fun q => ({q} : Pattern)) ∪
    D.sets.biUnion (fun B => B.powerset.image (insert (D.mark B))))

def cell (A X : Pattern) : ℚ := if X = A then 1 else 0

theorem read_cell (S : Finset Pattern) (g : Pattern → ℚ) (X : Pattern) (hx : X ∈ S) :
    (∑ A ∈ S, cell A X * g A) = g X := by simp [cell, hx]

theorem tabulate (S : Finset Pattern) (D : Design) (h : board D ⊆ S) (g : Pattern → ℚ) :
    (∑ A ∈ S, demand D (cell A) * g A) = demand D g := by
  have h₀ := h (mem_insert_self _ _)
  have h₁ (q : ℕ) (hq : q ∈ D.base) : ({q} : Pattern) ∈ S :=
    h (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hq)))
  have h₂ (B : Pattern) (hB : B ∈ D.sets) (X : Pattern) (hx : X ∈ B.powerset) :
      insert (D.mark B) X ∈ S :=
    h (mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨B,hB,mem_image_of_mem _ hx⟩)))
  unfold demand
  simp only [add_mul,sum_add_distrib,sum_mul]
  rw [read_cell _ _ _ h₀]
  congr 1
  · congr 1
    rw [sum_comm]
    exact sum_congr rfl fun q hq => read_cell _ _ _ (h₁ q hq)
  · rw [sum_comm]
    refine sum_congr rfl fun B hB => ?_
    rw [sum_comm]
    exact sum_congr rfl fun X hx => read_cell _ _ _ (h₂ B hB X hx)

theorem cell_count (N j : ℕ) (A : Pattern) :
    (∑ p ∈ activeRows N j, cell A (lab N p)) = freq N j A := by
  simp [cell,freq]

variable {ι : Type} (N j : ℕ) (I : Finset ι) (D : ι → Design)

theorem capacity_iff : Enough N j I D ↔
    ∀ A ∈ I.biUnion (fun i => board (D i)), (∑ i ∈ I, demand (D i) (cell A)) ≤ freq N j A := by
  constructor
  · intro h A _
    rw [← cell_count]
    exact h (cell A) (fun X => by unfold cell; split <;> norm_num)
  · intro h g hg
    let S := I.biUnion fun i => board (D i)
    calc
      _ = ∑ A ∈ S, (∑ i ∈ I, demand (D i) (cell A)) * g A := by
        simp only [sum_mul]
        rw [sum_comm (s:=S)]
        refine sum_congr rfl fun i hi => (tabulate _ _ ?_ g).symm
        exact fun A ha => mem_biUnion.mpr ⟨i,hi,ha⟩
      _ ≤ ∑ A ∈ S, freq N j A * g A :=
        sum_le_sum fun A ha => mul_le_mul_of_nonneg_right (h A ha) (hg A)
      _ ≤ _ := by
        simp only [← cell_count,sum_mul]
        rw [sum_comm]
        refine sum_le_sum fun p hp => ?_
        by_cases hx : lab N p ∈ S
        · exact le_of_eq (read_cell S g _ hx)
        · simpa [cell,hx] using hg (lab N p)

theorem budget_fit (D : Design) (N j : ℕ)
    (scope : ∀ C ⊆ primePool N, C.Nonempty → (∏ q ∈ C, q)^2 ≤ N →
      (C ∈ D.sets ↔ C ⊆ D.base ∧ 2 ≤ C.card))
    (marks : ∀ B ∈ D.sets, B.Nonempty ∧ D.mark B ∉ B ∧
      N < (∏ q ∈ insert (D.mark B) B, q)^2) :
    Fits D (cheap N (activeRows N j)) := by
  constructor
  · intro C hc
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hc
    obtain ⟨hsub,hne,_⟩ := mem_filter.mp h₁
    exact ⟨hne,scope C (mem_powerset.mp hsub) hne h₂⟩
  · intro B hb
    obtain ⟨hn,ht,hx⟩ := marks B hb
    exact ⟨hn,ht,fun g => hx.not_ge (mem_filter.mp g).2⟩

theorem lower_from_counts (h : ∀ i ∈ I, Fits (D i) (cheap N (activeRows N j)))
    (ht : ∀ A ∈ I.biUnion (fun i => board (D i)),
      (∑ i ∈ I, demand (D i) (cell A)) ≤ freq N j A)
    (hs : 0 < spend I D) (hw : 2 * spend I D ≤ (signal I D)^2)
    (w : ℕ →₀ ℚ) (ha : allowed N w) :
    2 ≤ energy N (activeRows N j) w := by
  rw [mul_comm] at hw
  exact le_of_mul_le_mul_left
    (hw.trans (sharp _ _ _ _ h ((capacity_iff _ _ _ _).mpr ht) hs w ha)) hs

end Xinghan.Marker
