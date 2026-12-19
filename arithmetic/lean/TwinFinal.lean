import TwinDrift
import TwinEnergy

namespace Xinghan.TwinGate
open PrimeStep PeakDescent Orbit Absorb GapLift Finset
open scoped Classical

def Diff (m : ℕ) := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p=q+2*m

theorem actual_diff {m : ℕ} (u : 2 < m) :
    Diff m ↔ ∃ q, Shift m q := by
  constructor
  · rintro ⟨p,q,h,k,e⟩
    have z := h.eq_two_or_odd.resolve_left (by omega)
    have t := k.two_le
    exact ⟨q,by omega,k,by rwa [show 2*m+q=p by omega]⟩
  rintro ⟨q,_,a,b⟩
  exact ⟨2*m+q,q,b,a,by omega⟩

theorem alone {w : ℕ → ℕ → ℝ} {θ K s : ℝ}
    (a : Allocation w) (b : Balanced w (price s)) (p : Thin θ K)
    (t : 0 ≤ θ) (u : θ < s) :
    ∀ m, ¬PrimeReach m ↔ Root m ∧ ¬Diff m := by
  intro m
  rw [isolation (no_active a b p t u)]
  apply and_congr_right
  intro k
  rw [actual_diff k.1,not_exists]

theorem paired {w : ℕ → ℕ → ℝ} {θ K s : ℝ}
    (a : Allocation w) (b : Balanced w (price s)) (p : Thin θ K)
    (t : 0 ≤ θ) (u : θ < s) :
    ParallelogramRigidity ↔ ∀ m, 2 < m → Split m ∨ Diff m := by
  rw [rigidity_iff_reach]
  constructor
  · intro h m l
    by_contra! n
    exact (alone a b p t u m).mpr ⟨⟨l,n.1⟩,n.2⟩ (h m)
  intro h m
  by_contra n
  obtain ⟨⟨l,k⟩,g⟩ := (alone a b p t u m).mp n
  exact g ((h m l).resolve_left k)

theorem share_bridge {w : ℕ → ℕ → ℝ} {θ K s : ℝ}
    (a : Allocation w) (b : Balanced w (price s)) (p : Thin θ K)
    (t : 0 ≤ θ) (u : θ < s) :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔
      ((∃ m, Root m) → ∃ m, Root m ∧ ¬Diff m) := by
  rw [isolated_bridge (no_active a b p t u)]
  have e : (∃ m, Root m ∧ ∀ q, ¬Shift m q) ↔ ∃ m, Root m ∧ ¬Diff m := by
    apply exists_congr
    intro m
    apply and_congr_right
    intro k
    rw [actual_diff k.1,not_exists]
  rw [e]

theorem trivial_thin : Thin 1 2 := by
  intro B b
  have h : (dark B).card ≤ 2*B :=
    (card_le_card (filter_subset _ _)).trans (by rw [card_range];omega)
  rw [Real.rpow_one]
  exact_mod_cast h

end Xinghan.TwinGate

#print axioms Xinghan.TwinGate.minimal
#print axioms Xinghan.TwinGate.private_parent
#print axioms Xinghan.TwinGate.clash
#print axioms Xinghan.TwinGate.pay
#print axioms Xinghan.TwinGate.strip
#print axioms Xinghan.TwinGate.remaining
#print axioms Xinghan.TwinGate.finite_cover
#print axioms Xinghan.TwinGate.bridge
#print axioms Xinghan.TwinGate.inward
#print axioms Xinghan.TwinGate.forbidden_progression
#print axioms Xinghan.TwinGate.am
#print axioms Xinghan.TwinGate.blocked
#print axioms Xinghan.TwinGate.active_dark
#print axioms Xinghan.TwinGate.nonterminal
#print axioms Xinghan.TwinGate.equal_valid
#print axioms Xinghan.TwinGate.payment
#print axioms Xinghan.TwinGate.grow
#print axioms Xinghan.TwinGate.extinct
#print axioms Xinghan.TwinGate.all_reached
#print axioms Xinghan.TwinGate.band
#print axioms Xinghan.TwinGate.inject
#print axioms Xinghan.TwinGate.restricted
#print axioms Xinghan.TwinGate.total
#print axioms Xinghan.TwinGate.total_energy
#print axioms Xinghan.TwinGate.independent
#print axioms Xinghan.TwinGate.productive
#print axioms Xinghan.TwinGate.shortcut
#print axioms Xinghan.TwinGate.shortfall
#print axioms Xinghan.TwinGate.no_active
#print axioms Xinghan.TwinGate.isolation
#print axioms Xinghan.TwinGate.isolated_bridge
#print axioms Xinghan.TwinGate.actual_diff
#print axioms Xinghan.TwinGate.alone
#print axioms Xinghan.TwinGate.paired
#print axioms Xinghan.TwinGate.share_bridge
#print axioms Xinghan.TwinGate.trivial_thin
