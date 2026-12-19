import NearEntry
import HillEscape

namespace Xinghan.Pedigree
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset Force Recede Near
open scoped Classical
variable {S P : ℕ → Prop} {x y u v r s t p q m n k h B H a b l M : ℕ}
variable {U V F T J Z : Finset ℕ}

/-- Every descendant still has access to m. -/
def Only (m x : ℕ) := ∀ v, Drain x v → Drain v m

def Both (m x : ℕ) := Drain x m ∧ ¬Only m x

def Fracture (m r : ℕ) := ∃ x y, Fall r x ∧ Fall r y ∧ Only m x ∧ ¬ Drain y m

theorem Only.ends (a : Only m x) : Drain x m := a _ (.stop _)

theorem Only.below (a : Only m x) (e : Drain x y) : Only m y :=
  fun _ d => a _ (descend e d)

theorem Only.criterion (a : Only m x) : CanJoin x y ↔ Drain y m := by
  constructor
  · rintro ⟨z,d,k⟩
    exact descend k (a z d)
  exact fun d => ⟨_,a.ends,d⟩

theorem Only.unique (a : Only m x) (b : Only n x) : m=n := by
  exact le_antisymm (drains_le (a n b.ends)) (drains_le (b m a.ends))

theorem Only.terminal (a : Terminal m) : Only m m := by
  intro y d
  cases d with
  | stop => exact .stop _
  | cons e _ => exact (a _ e).elim

theorem Only.not_ground (q : Only m x) (p : 0 < m) : ¬ Ground x := by
  intro e
  have := drains_le (q 0 e)
  omega

theorem Both.up (a : Both m y) (d : Drain x y) : Both m x :=
  ⟨descend d a.1,fun k => a.2 (k.below d)⟩

theorem Fracture.exit (h : Fracture m r) : Hill.Exit m r := by
  obtain ⟨x,y,e,f,a,b⟩ := h
  exact ⟨_,_,e,f,a.ends,b⟩

theorem Fracture.bad (h : Fracture m r) : ¬JoinAt r := by
  obtain ⟨x,y,e,f,a,b⟩ := h
  exact fun j => b (a.criterion.mp (j _ _ e f))

theorem exit_mixed (h : Hill.Exit m r) : Both m r := by
  obtain ⟨x,y,e,f,a,b⟩ := h
  exact ⟨.cons e a,fun k => b (k y (.cons f (.stop _)))⟩

/-- At a mixed point, either a direct fracture occurs or a mixed child exists. -/
theorem split_or_pass (a : Terminal m) (h : Both m r) : Fracture m r ∨ ∃ x, Fall r x ∧ Both m x := by
  by_cases z : ∃ x, Fall r x ∧ Both m x
  · exact .inr z
  left
  have y : ∃ y, Fall r y ∧ ¬Drain y m := by
    by_contra! t
    apply h.2
    intro u d
    cases d with
    | stop => exact h.1
    | cons f p => exact (show Only m _ from by
        by_contra b; exact z ⟨_,f,t _ f,b⟩) _ p
  obtain ⟨y,f,w⟩ := y
  obtain ⟨g,b⟩ := h
  cases g with
  | stop => exact (a _ f).elim
  | cons e p =>
    exact ⟨_,_,e,f,by by_contra k; exact z ⟨_,e,p,k⟩,w⟩

theorem mixed_iff (a : Terminal m) :
    Both m r ↔ ∃ t, Drain r t ∧ Fracture m t := by
  constructor
  · intro b
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      rcases split_or_pass a b with q | ⟨x,e,d⟩
      · exact ⟨_,.stop _,q⟩
      obtain ⟨t,p,j⟩ := ih x e.lt d
      exact ⟨t,.cons e p,j⟩
  rintro ⟨t,d,q⟩
  exact (exit_mixed q.exit).up d

theorem first_true (a : Terminal m) (q : Hill.First m r) : Fracture m r := by
  rcases split_or_pass a (exit_mixed q.1) with b | ⟨x,e,p⟩
  · exact b
  obtain ⟨t,d,f⟩ := (mixed_iff a).mp p
  exact False.elim (q.2 _ ((drains_le d).trans_lt e.lt) f.exit)

theorem compelled (a : Root m) (c : PrimeReach m) :
    ∃ r, Hill.First m r ∧ Fracture m r := by
  obtain ⟨r,q⟩ := Hill.first_per_sink a.1 a.2 c
  exact ⟨_,q,first_true (Hill.terminal a.1 a.2) q⟩

theorem terminal_bridge :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔
      ((∀ n, PrimeReach n) → ∀ m, Root m → ∀ r, ¬Fracture m r) := by
  rw [bridge_residual]
  constructor
  · exact fun g c m q => (q.2 (g c m q.1.le)).elim
  intro g c
  apply no_roots.mpr
  intro m q
  obtain ⟨r,_,u⟩ := compelled q (c m)
  exact g c m q r u

end Xinghan.Pedigree
