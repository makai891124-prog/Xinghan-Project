import PeakTest

namespace Xinghan.Absorb
open PrimeStep PeakDescent Finset
open scoped Classical
variable {B m r : ℕ}

noncomputable def seats (B : ℕ) := (range (B+1)).filter Root
noncomputable def keep (B : ℕ) := (seats B).filter (Low B)
noncomputable def batch (r : ℕ) := (range r).filter (Death r)
noncomputable def peaks (B : ℕ) := (range (B+1)).filter Merge

theorem bm : m ∈ batch r ↔ Death r m := by
  simp only [batch,mem_filter,mem_range]
  exact ⟨And.right,fun d => ⟨d.1,d⟩⟩

theorem split_total (B : ℕ) :
    (range (B+1)).biUnion batch = (seats B).filter (fun m => ¬Low B m) := by
  ext m
  constructor
  · intro a
    obtain ⟨r,b,c⟩ := mem_biUnion.mp a
    have d := bm.mp c
    have h := mem_range.mp b
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (d.1.trans h),d.root⟩,
      d.root.lost.mp ⟨r,by omega,d⟩⟩
  intro a
  obtain ⟨u,h⟩ := mem_filter.mp a
  obtain ⟨r,b,d⟩ := (mem_filter.mp u).2.lost.mpr h
  exact mem_biUnion.mpr ⟨r,mem_range.mpr (by omega),bm.mpr d⟩

theorem count (B : ℕ) :
    (keep B).card + ∑ r ∈ range (B+1), (batch r).card = (seats B).card := by
  have h : (↑(range (B+1)) : Set ℕ).PairwiseDisjoint batch := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun a s t => ne ((bm.mp s).unique (bm.mp t))
  rw [←card_biUnion h,split_total]
  exact card_filter_add_card_filter_not (Low B)

theorem peak_bound (B : ℕ) :
    (keep B).card + (peaks B).card ≤ (seats B).card := by
  refine le_trans ?_ (count B).le
  apply Nat.add_le_add_left
  have e : (peaks B).card = ∑ r ∈ range (B+1), if Merge r then 1 else 0 := by
    simp [peaks]
  rw [e]
  apply sum_le_sum
  intro r _
  split
  · rename_i h
    obtain ⟨m,d⟩ := merge_iff.mp h
    exact card_pos.mpr ⟨m,bm.mpr d⟩
  omega

/-- Half of the actual exceptional even integer is used as graph vertex. -/
def EmptyInput : Prop := ∀ θ : ℝ, 29/225 < θ →
  ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 1 ≤ B → ((seats B).card:ℝ) ≤ C*(B:ℝ)^θ

theorem sparse (e : EmptyInput) {θ : ℝ} (a : 29/225 < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 1 ≤ B →
      ((keep B).card:ℝ) + (peaks B).card ≤ C*(B:ℝ)^θ := by
  obtain ⟨C,h,u⟩ := e θ a
  exact ⟨C,h,fun b hb => le_trans (by exact_mod_cast peak_bound b) (u b hb)⟩

end Xinghan.Absorb

