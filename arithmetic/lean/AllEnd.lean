import AllPick
import AllCone
import AllDual

namespace Xinghan.InfiniteRows
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate PrimeRows Late Finset Filter
open scoped Classical
variable {p q r m x y z a b t N B H i : ℕ} {F : ℕ → ℕ}

def CanJoin (x y : ℕ) := ∃ z, Drain x z ∧ Drain y z

theorem common_once (s : Coherent F) :
    Common F x ↔ ∃ i, CanJoin x (F i) := by
  constructor
  · rintro ⟨z,d,v⟩
    obtain ⟨i,t⟩ := (seen_once s).mp v
    exact ⟨i,z,d,t⟩
  rintro ⟨i,z,d,t⟩
  exact ⟨z,d,(s.2 i).below t⟩

theorem common_tail (s : Coherent F) :
    Common F x ↔ ∀ᶠ i : ℕ in atTop, CanJoin x (F i) := by
  constructor
  · rintro ⟨z,d,v⟩
    filter_upwards [v] with i t
    exact ⟨z,d,t⟩
  intro h
  obtain ⟨n,k⟩ := eventually_atTop.mp h
  exact (common_once s).mpr ⟨n,k n le_rfl⟩

theorem tail_goldbach (s : Coherent F) :
    BinaryGoldbach ↔ ¬VisibleRoot F ∧
      ∀ x, ∀ᶠ i : ℕ in atTop, CanJoin x (F i) := by
  simp only [←common_tail s]
  rw [terminal_test s,no_roots]
  constructor
  · intro n
    refine ⟨?_,fun x h => (n x h).elim⟩
    rintro ⟨x,h,_⟩
    exact n x h
  exact fun ⟨n,h⟩ x g => n ⟨x,g,h x g⟩

theorem all_forks_scarce (s : Coherent F) (n : ¬VisibleRoot F) (h : ∀ x, PrimeReach x) (v : Root m) :
    ∃ H, Arrival F H m ∧ ¬JoinAt H ∧
      (shifts H).card ≤ (missing F (6*H)).card := by
  obtain ⟨H,t⟩ := first_arrival (F:=F)
    s v (fun g => n ⟨m,v,g⟩) (h m)
  exact ⟨H,t,t.failure,invisible_bound t.witness.1⟩

theorem selected_profile (T : Tables) :
    ∃ f, T.Solution f ∧ (∀ x, T.R x ↔ ∃ i, Drain (T.low f i) x) ∧
      (∀ U : Finset ℕ, (∀ x ∈ U, T.R x) →
        ∀ᶠ i : ℕ in atTop, ∀ z ∈ U, Drain (T.low f i) z ∧ Drain (T.high f i) z ∧
          Drain (f i).1 z) := by
  obtain ⟨f,h⟩ := T.solve
  refine ⟨f,h,fun x => (h.observation x).symm.trans (seen_once h.compat),?_⟩
  exact fun U k => (eventually_all_finset U).mpr (fun x b => h.allThree x (k _ b))

end Xinghan.InfiniteRows

#print axioms Xinghan.InfiniteRows.budget_one
#print axioms Xinghan.InfiniteRows.infinite_choice
#print axioms Xinghan.InfiniteRows.shrink
#print axioms Xinghan.InfiniteRows.Game.nonnegative
#print axioms Xinghan.InfiniteRows.Game.visit_small
#print axioms Xinghan.InfiniteRows.Game.remains
#print axioms Xinghan.InfiniteRows.Game.use
#print axioms Xinghan.InfiniteRows.Game.update
#print axioms Xinghan.InfiniteRows.Game.average
#print axioms Xinghan.InfiniteRows.Game.next_move
#print axioms Xinghan.InfiniteRows.Game.selected
#print axioms Xinghan.InfiniteRows.Game.agree
#print axioms Xinghan.InfiniteRows.Game.schedule
#print axioms Xinghan.InfiniteRows.descend
#print axioms Xinghan.InfiniteRows.Seen.below
#print axioms Xinghan.InfiniteRows.Seen.child
#print axioms Xinghan.InfiniteRows.seen_once
#print axioms Xinghan.InfiniteRows.together
#print axioms Xinghan.InfiniteRows.visible_reach
#print axioms Xinghan.InfiniteRows.reach_ground
#print axioms Xinghan.InfiniteRows.step_iff
#print axioms Xinghan.InfiniteRows.visible_iff
#print axioms Xinghan.InfiniteRows.fixed_fork
#print axioms Xinghan.InfiniteRows.located
#print axioms Xinghan.InfiniteRows.mate_eq
#print axioms Xinghan.InfiniteRows.token_ray
#print axioms Xinghan.InfiniteRows.copy_mem
#print axioms Xinghan.InfiniteRows.copy_card
#print axioms Xinghan.InfiniteRows.hit_four
#print axioms Xinghan.InfiniteRows.twice
#print axioms Xinghan.InfiniteRows.no_single
#print axioms Xinghan.InfiniteRows.Block.closed
#print axioms Xinghan.InfiniteRows.Block.escape
#print axioms Xinghan.InfiniteRows.reaches
#print axioms Xinghan.InfiniteRows.goldbach_profile
#print axioms Xinghan.InfiniteRows.bridge
#print axioms Xinghan.InfiniteRows.vertical
#print axioms Xinghan.InfiniteRows.UpExit.invisible
#print axioms Xinghan.InfiniteRows.DownExit.region
#print axioms Xinghan.InfiniteRows.Common.reach
#print axioms Xinghan.InfiniteRows.terminal_test
#print axioms Xinghan.InfiniteRows.Lit.carry
#print axioms Xinghan.InfiniteRows.Lit.mono
#print axioms Xinghan.InfiniteRows.lit_ground
#print axioms Xinghan.InfiniteRows.first_arrival
#print axioms Xinghan.InfiniteRows.Arrival.witness
#print axioms Xinghan.InfiniteRows.Arrival.failure
#print axioms Xinghan.InfiniteRows.conflict_modes
#print axioms Xinghan.InfiniteRows.cannot_ground
#print axioms Xinghan.InfiniteRows.joint_before
#print axioms Xinghan.InfiniteRows.at_open
#print axioms Xinghan.InfiniteRows.local_joint
#print axioms Xinghan.InfiniteRows.invisible_bound
#print axioms Xinghan.InfiniteRows.cap_open
#print axioms Xinghan.InfiniteRows.two_failures
#print axioms Xinghan.InfiniteRows.reserve_step
#print axioms Xinghan.InfiniteRows.Tables.solve
#print axioms Xinghan.InfiniteRows.common_once
#print axioms Xinghan.InfiniteRows.common_tail
#print axioms Xinghan.InfiniteRows.tail_goldbach
#print axioms Xinghan.InfiniteRows.all_forks_scarce
#print axioms Xinghan.InfiniteRows.selected_profile

