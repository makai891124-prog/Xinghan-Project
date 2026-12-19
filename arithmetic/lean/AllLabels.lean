import AllEnd

namespace Xinghan.InfiniteRows
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate PrimeRows Late Finset Filter
open scoped Classical
variable {p q r m x y z a b t N B H i : ℕ} {F : ℕ → ℕ}

/-- All row labels arising before an opening or supporting its
incoming edge, with one joint numerical bound. -/
noncomputable def rowLabels (F : ℕ → ℕ) (B : ℕ) :=
  ((missing F B) ×ˢ (missing F B)).image (fun w => w.1 + w.2)

theorem row_card (F : ℕ → ℕ) (B : ℕ) :
    (rowLabels F B).card ≤ (missing F B).card^2 := by
  unfold rowLabels
  apply card_image_le.trans
  rw [card_product,pow_two]

theorem two_ends (h : x+y ≤ B) (d : ¬Seen F x) (e : ¬Seen F y) :
    x+y ∈ rowLabels F B := by
  exact mem_image.mpr ⟨(x,y),mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr (by change x<B+1;omega),d⟩,
     mem_filter.mpr ⟨mem_range.mpr (by change y<B+1;omega),e⟩⟩,rfl⟩

theorem internal_row (n : ¬VisibleRoot F) (v : ¬Arrived p H m) (l : m ≤ H)
    (k : Link H m y) (e : Fall x y) (h : x+y ≤ B) :
    x+y ∈ rowLabels F B := by
  have i := (joint_before n v l k).1
  exact two_ends h (fun w => i (w.child e)) i

theorem opening_row (n : ¬VisibleRoot F) (h : OpenAt r m H) (l : 2*H ≤ B) :
    ∃ x, Fall H x ∧ Link (H-1) m x ∧ H+x ∈ rowLabels F B := by
  obtain ⟨x,y,e,_,k,_⟩ := h.witness
  have d := h.2.1
  have t := h.1.2.1.1
  exact ⟨x,e,k,internal_row n h.2.2.1 (by omega) k e (by have := e.lt;omega)⟩

end Xinghan.InfiniteRows

#print axioms Xinghan.InfiniteRows.row_card
#print axioms Xinghan.InfiniteRows.two_ends
#print axioms Xinghan.InfiniteRows.internal_row
#print axioms Xinghan.InfiniteRows.opening_row

