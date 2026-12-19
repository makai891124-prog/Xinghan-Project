import AllEscape

namespace Xinghan.InfiniteRows
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate PrimeRows Late Finset Filter
open scoped Classical
variable {p q r m x y z a b t N B H i : ℕ} {F : ℕ → ℕ}

variable {c : ℝ}

theorem cannot_ground (v : ¬Arrived p B x) (l : x ≤ B) : ¬Ground x :=
  fun k => v ⟨0,subpath l k,fun d => by have := d.1;omega⟩

theorem joint_before (n : ¬VisibleRoot F) (v : ¬Arrived p B m) (l : m ≤ B)
    (k : Link B m x) : Joint F x := by
  have t : x ≤ B := by
    by_cases w : x=m
    · omega
    exact k.symm.starts w
  have u := cannot_ground (p:=p) (fun a => v (Arrived.along (m:=x) a k)) t
  exact ⟨fun h => u (visible_iff.mp n _ h),u⟩

theorem at_open (n : ¬VisibleRoot F) (h : OpenAt r m H) : ¬Seen F H := by
  obtain ⟨x,y,e,_,j,_⟩ := h.witness
  have d := h.2.1
  have t := h.1.2.1.1
  exact fun a => (joint_before n h.2.2.1 (by omega) j).1 (a.child e)

theorem local_joint (u : 0 < c) (g : GapInput c) (n : ¬VisibleRoot F) :
    ∃ P, ∀ p ≥ P, ∀ B m, m ≤ B → ¬Arrived p B m →
      ∀ x, Link B m x → Joint F x ∧ Closed c x := by
  obtain ⟨P,k,_⟩ := all_tests u g
  exact ⟨P,fun p d _ _ l v _ t => ⟨joint_before n v l t,whole u (k.mono d) l v t⟩⟩

/-- Match each invisible vertex to all its actual fixed-difference
prime pairs, with no multiplicity at that target. -/
noncomputable def shifts (x : ℕ) := (range (5*x+1)).filter (Shift x)
noncomputable def missing (F : ℕ → ℕ) (B : ℕ) :=
  (range (B+1)).filter (fun x => ¬Seen F x)

theorem invisible_bound (d : ¬Seen F x) :
    (shifts x).card ≤ (missing F (6*x)).card := by
  apply card_le_card_of_injOn (fun q => x+q)
  · intro q hq
    obtain ⟨b,w⟩ := mem_filter.mp hq
    rw [mem_range] at b
    exact mem_filter.mpr ⟨mem_range.mpr (by change x+q < 6*x+1; omega),fun g => d (g.child (shift_edge w))⟩
  intro i _ j _ h
  exact Nat.add_left_cancel h

theorem cap_open (n : ¬VisibleRoot F) (h : OpenAt r m H) :
    (shifts H).card ≤ (missing F (6*H)).card :=
  invisible_bound (at_open n h)

theorem two_failures (n : ¬VisibleRoot F) (u : 0 < c) (g : GapInput c) :
    ∃ P, ∀ p ≥ P, ∀ B m, m ≤ B → ¬Arrived p B m →
      ∀ x, Link B m x → shortage c x ∧ (shifts x).card ≤ (missing F (6*x)).card := by
  obtain ⟨P,k⟩ := local_joint u g n
  refine ⟨P,fun p t B m d h x a => ?_⟩
  obtain ⟨b,w⟩ := k p t B m d h x a
  exact ⟨w.self.2,invisible_bound b.1⟩

end Xinghan.InfiniteRows

