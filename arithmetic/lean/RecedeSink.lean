import RecedeGate

namespace Xinghan.Recede
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset Force
open scoped Classical
variable {S T : ℕ → Prop} {x y u v r s t p q m n k h B H : ℕ}

open Filter
variable {f : ℕ → ℕ}

def Defect (S : ℕ → Prop) (r : ℕ) := Gate S r ∧ ¬JoinAt r

namespace Region
variable (a : Region S)
include a

theorem failed_below (k : Gate S r) : ∃ t, Drain r t ∧ Defect S t := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases j : JoinAt r
    · obtain ⟨g,x,e,i⟩ := k
      cases g with
      | stop => have := e.lt;omega
      | cons h y =>
        obtain ⟨t,d,u⟩ := a.retreat ⟨.cons h y,x,e,i⟩ j h y
        obtain ⟨z,b,v⟩ := ih t (lt_of_le_of_lt (drains_le d) h.lt) u
        exact ⟨_,.cons h (descend d b),v⟩
    exact ⟨_,.stop _,k,j⟩

theorem every_branch (k : Gate S r) (j : JoinAt r) (e : Fall r y) (v : Ground y) :
    ∃ t, Drain y t ∧ Defect S t := by
  obtain ⟨u,d,q⟩ := a.retreat k j e v
  obtain ⟨t,b,p⟩ := a.failed_below q
  exact ⟨t,descend d b,p⟩

theorem sink (g : Ground x) (b : Hits S x) : ∃ t, Drain x t ∧ Defect S t := by
  obtain ⟨z,k,d⟩ := b
  obtain ⟨_,r,f,e⟩ := (a.hit_or_gate d k).resolve_left (fun n => a.outside x n g)
  obtain ⟨t,h,v⟩ := a.failed_below e
  exact ⟨_,descend f h,v⟩

theorem sees_defect (v : Coherent f) :
    (∃ x, S x ∧ Seen f x) ↔ ∃ t, Defect S t ∧ Seen f t := by
  constructor
  · rintro ⟨x,i,o⟩
    obtain ⟨N,g⟩ := eventually_atTop.mp (Filter.Eventually.and v.1 o)
    obtain ⟨q,b⟩ := g N le_rfl
    obtain ⟨t,d,e⟩ := a.sink q ⟨x,i,b⟩
    exact ⟨_,e,(v.2 N).below d⟩
  rintro ⟨t,⟨⟨_,x,e,i⟩,_⟩,j⟩
  exact ⟨x,i,j.child e⟩

theorem dichotomy {A : Spread} (v : Coherent f) (b : A.Regular f) :
    (∃ t s, Defect S t ∧ A.P s ∧ Drain s t ∧
      (∀ z < s, Drain z t → ¬A.P z) ∧
      ∀ x, A.D x → A.L x s → Drain x t) ∨
    (∀ x, Hits S x → ¬A.P x) := by
  by_cases n : ∃ x, S x ∧ Seen f x
  · obtain ⟨t,e,d⟩ := (a.sees_defect v).mp n
    obtain ⟨s,p,j,u,z⟩ := A.first_record t ((A.recorded_iff b).mpr d)
    exact .inl ⟨t,s,e,p,j,u,z⟩
  refine .inr ?_
  rintro x ⟨y,k,w⟩ p
  exact n ⟨y,k,(A.recorded_iff b).mp ⟨x,p,w⟩⟩

theorem forced_defect {A : Spread} (b : A.Regular f)
    (g : Ground y) (p : A.P y) (k : Gate S r) (e : Fall r y)
    (n : ¬∃ z, Defect S z ∧ Seen f z) : Defect S r := by
  refine ⟨k,fun j => ?_⟩
  obtain ⟨z,d,u⟩ := a.every_branch k j e g
  exact n ⟨z,u,(A.recorded_iff b).mp ⟨y,p,d⟩⟩

end Region

end Xinghan.Recede
