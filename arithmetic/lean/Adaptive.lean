import RedDecision
namespace Xinghan.Red
open Finset

/-- After the visible factor d is supplied, every positive modulus can
depend on all earlier answers. The input x is the complement N-p. -/
inductive Protocol where
  | done (v : ℕ)
  | ask (q : ℕ) (hq : 0 < q) (next : ℕ → Protocol)

namespace Protocol

def run : Protocol → ℕ → ℕ × ℕ
  | done v, _ => (1,v)
  | ask q _ next, x =>
    let a := (next (x%q)).run x
    (Nat.lcm q a.1,a.2)

theorem cylinder (T : Protocol) (x y : ℕ) (h : x ≡ y [MOD (T.run x).1]) :
    T.run x = T.run y := by
  induction T with
  | done => rfl
  | ask q hq next ih =>
    simp only [run] at h ⊢
    have e : x % q = y % q := Nat.ModEq.of_dvd (Nat.dvd_lcm_left _ _) h
    have t := ih (x%q) (Nat.ModEq.of_dvd (Nat.dvd_lcm_right _ _) h)
    rw [← e,t]

/-- Replacing a hidden cofactor by a congruent one does not change
the answer or the accumulated cost of the adaptive protocol. -/
theorem reuse (T : Protocol) (d u v : ℕ)
    (h : u ≡ v [MOD (T.run (d*u)).1]) : T.run (d*u) = T.run (d*v) :=
  cylinder T _ _ (h.mul_left d)

/-- Stop just before the first test that would exceed the budget. -/
def stop (B : ℕ) (m : ℕ) : Protocol → Protocol
  | done v => done v
  | ask q hq next => if Nat.lcm m q ≤ B then
      ask q hq (fun a => stop B (Nat.lcm m q) (next a)) else done 0

theorem cheap (T : Protocol) (B m x : ℕ) (h : m ≤ B) :
    Nat.lcm m (((T.stop B m).run x).1) ≤ B := by
  induction T generalizing m with
  | done => simpa [stop,run] using h
  | ask q hq next ih =>
    rw [stop]
    split
    · rename_i h'
      simpa only [run,← Nat.lcm_assoc] using ih (x%q) _ h'
    · simpa [run] using h

theorem unchanged (T : Protocol) (B m x : ℕ)
    (h : Nat.lcm m (T.run x).1 ≤ B) : (T.stop B m).run x = T.run x := by
  induction T generalizing m with
  | done => rfl
  | ask q hq next ih =>
    simp only [run,← Nat.lcm_assoc] at h
    have he : Nat.lcm m q ≤ B := by
      have ht : 0 < ((next (x%q)).run x).1 := by
        suffices ∀ t : Protocol, 0 < (t.run x).1 from this _
        intro t
        induction t with
        | done => exact Nat.one_pos
        | ask a ha g hi => exact Nat.lcm_pos ha (hi (x%a))
      by_cases h0 : m = 0
      · simp [h0]
      exact (Nat.le_of_dvd (Nat.lcm_pos (Nat.lcm_pos (by omega) hq) ht)
        (Nat.dvd_lcm_left _ _)).trans h
    rw [stop,ite_eq_left he]
    simp only [run,ih (x%q) _ h]

theorem error_cost (R : Finset ℕ) (g y : ℕ → ℕ) (T : ℕ → Protocol) (B : ℕ) :
    (R.filter fun p => (((T p).stop B 1).run (g p)).2 ≠ y p).card ≤
    (R.filter fun p => ((T p).run (g p)).2 ≠ y p).card +
    (R.filter fun p => B < ((T p).run (g p)).1).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro p hp
  obtain ⟨hr,he⟩ := mem_filter.mp hp
  rcases lt_or_ge B ((T p).run (g p)).1 with h|h
  · exact mem_union_right _ (mem_filter.mpr ⟨hr,h⟩)
  · rw [unchanged _ _ _ _ (by simpa using h)] at he
    exact mem_union_left _ (mem_filter.mpr ⟨hr,he⟩)

end Protocol
end Xinghan.Red
