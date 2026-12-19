import AllObserve

namespace Xinghan.InfiniteRows
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate PrimeRows Late Finset Filter
open scoped Classical
variable {p q r m x y z a b t N B H i : ℕ} {F : ℕ → ℕ}

variable {S : ℕ → Prop}

def Joint (F : ℕ → ℕ) (x : ℕ) := ¬Seen F x ∧ ¬Ground x

structure Block (F : ℕ → ℕ) (S : ℕ → Prop) : Prop where
  nonempty : ∃ x, S x
  inside : ∀ x, S x → Joint F x
  saturated : ∀ x y, Fall x y → Joint F x → Joint F y → (S x ↔ S y)

def UpExit (S : ℕ → Prop) := ∃ r x, Fall r x ∧ S x ∧ Ground r
def DownExit (F : ℕ → ℕ) (S : ℕ → Prop) := ∃ x y, S x ∧ Fall x y ∧ Seen F y

theorem Block.closed (k : Block F S) (a : ¬UpExit S) (b : ¬DownExit F S)
    (e : Fall r x) : S r ↔ S x := by
  constructor
  · intro h
    have d := k.inside r h
    have t : Joint F x := ⟨fun u => b ⟨r,x,h,e,u⟩,Orbit.down d.2 e⟩
    exact (k.saturated _ _ e d t).mp h
  intro h
  have d := k.inside x h
  have t : Joint F r := ⟨fun u => d.1 (u.child e),fun u => a ⟨r,x,e,h,u⟩⟩
  exact (k.saturated _ _ e t d).mpr h

theorem Block.escape (k : Block F S) (h : ∀ x, PrimeReach x) :
    UpExit S ∨ DownExit F S := by
  by_contra! bad
  have away (z : ℕ) (hz : PrimeReach z) : ¬S z := by
    obtain ⟨B,c⟩ := reach_iff.mp hz
    clear hz
    induction c with
    | zero => exact fun w => (k.inside _ w).2 (.stop _)
    | up e _ _ ih => exact fun w => ih ((k.closed bad.1 bad.2 e).mp w)
    | down e _ _ ih => exact fun w => ih ((k.closed bad.1 bad.2 e).mpr w)
  obtain ⟨x,v⟩ := k.nonempty
  exact away _ (h x) v

def Island (F : ℕ → ℕ) := ∃ S, Block F S ∧ ¬UpExit S ∧ ¬DownExit F S

theorem reaches (s : Coherent F) :
    (∀ x, PrimeReach x) ↔ ¬Island F := by
  constructor
  · rintro k ⟨S,b,u,v⟩
    exact (b.escape k).elim u v
  intro g x
  by_contra d
  apply g
  refine ⟨fun z => ¬PrimeReach z,⟨⟨x,d⟩,?_,?_⟩,?_,?_⟩
  · exact fun _ h => ⟨fun u => h (visible_reach s u),fun u => h (reach_ground u)⟩
  · exact fun _ _ e _ _ => not_congr (step_iff e)
  · rintro ⟨r,y,e,h,k⟩
    exact h ((step_iff e).mp (reach_ground k))
  rintro ⟨r,y,h,e,k⟩
  exact h ((step_iff e).mpr (visible_reach s k))

theorem goldbach_profile :
    BinaryGoldbach ↔ ¬VisibleRoot F ∧ ∀ x, ¬Joint F x := by
  rw [visible_iff,goldbach_iff_ground]
  constructor
  · exact fun k => ⟨fun x _ => k x,fun x d => d.2 (k x)⟩
  rintro ⟨u,v⟩ x
  by_cases t : Seen F x
  · exact u x t
  exact Classical.byContradiction fun n => v x ⟨t,n⟩

theorem bridge (s : Coherent F) : (BinaryGoldbach ↔ ParallelogramRigidity) ↔
    (VisibleRoot F ∨ (∃ x, Joint F x) → Island F) := by
  rw [goldbach_profile (F:=F),rigidity_iff_reach,reaches s]
  have j : Island F → ∃ x, Joint F x := by
    rintro ⟨S,k,_⟩
    obtain ⟨x,t⟩ := k.nonempty
    exact ⟨x,k.inside _ t⟩
  rw [show (∀ x, ¬Joint F x) ↔ ¬∃ x, Joint F x by simp]
  tauto

theorem vertical (k : ∀ x, PrimeReach x)
    (n : ¬VisibleRoot F) (b : Block F S) : UpExit S := by
  rcases b.escape k with v|⟨x,y,h,e,z⟩
  · exact v
  exact ((b.inside _ h).2 (.cons e ((visible_iff.mp n) _ z))).elim

theorem UpExit.invisible (k : Block F S) (e : Fall r x) (d : S x) :
    ¬Seen F r := fun h => (k.inside x d).1 (h.child e)

theorem DownExit.region (k : Block F S) (d : S x) (e : Fall x y) (g : Seen F y) :
    ¬Ground y ∧ VisibleRoot F := by
  have v := Orbit.down (k.inside x d).2 e
  exact ⟨v,Classical.byContradiction fun n => v (visible_iff.mp n _ g)⟩

end Xinghan.InfiniteRows

