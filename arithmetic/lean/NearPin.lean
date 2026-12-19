import NearEntry

namespace Xinghan.Near
open PrimeStep PeakDescent PrimeRows Orbit Absorb Late InfiniteRows Finset Force Recede Flight
open scoped Classical
variable {S P : ℕ → Prop} {x y u v r s t p q m n k h B H a b l M : ℕ}
variable {U V F T J Z : Finset ℕ}

def anchor (x : ℕ) := if x%3=0 then 3*(x%2) else 2-x%2

def banned (x y q : ℕ) : Finset ℕ :=
    {x%q,(q-x%q)%q,y%q,(q-y%q)%q}

theorem small (x : ℕ) : anchor x ≤ 3 := by
  unfold anchor; split <;> omega

theorem admissible (x : ℕ) (h : q.Prime) :
    ∃ a < q, a ∉ banned x (anchor x) q := by
  by_cases u : q=2
  · subst q
    refine ⟨1-x%2,by omega,?_⟩
    unfold anchor
    split <;> simp only [banned,mem_insert,mem_singleton] <;> omega
  by_cases v : q=3
  · subst q
    by_cases a : x%3=0
    · refine ⟨1,by omega,?_⟩
      simp only [anchor,ite_eq_left a,banned,mem_insert,mem_singleton]
      have j : x%2=0 ∨ x%2=1 := by omega
      rcases j with k | k <;> rw [k] <;> omega
    refine ⟨0,by omega,?_⟩
    simp only [anchor,ite_eq_right a,banned,mem_insert,mem_singleton]
    omega
  have b : (banned x (anchor x) q).card ≤ 4 := by
    unfold banned
    repeat' refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  by_contra! n
  have t : range q ⊆ banned x (anchor x) q := fun a k => n a (mem_range.mp k)
  have d := (card_le_card t).trans b
  rw [card_range] at d
  have := h.two_le
  have := h.eq_two_or_odd
  omega

theorem tiny_ground (h : y ≤ 3) : Ground y := by
  by_cases k : y ≤ 2
  · exact baseGround k
  have d : y=3 := by omega
  subst y
  have i : Ray 3 0 := by unfold Ray;decide
  exact .cons (edge i) (.stop _)

theorem tiny_clash (e : Ray r x) (v : Ray r (anchor x)) (a : ¬Ground x) :
    Ground r ∧ ¬JoinAt r := by
  refine ⟨.cons (edge v) (tiny_ground (small x)),fun j => ?_⟩
  obtain ⟨t,d,f⟩ := j _ _ (edge e) (edge v)
  exact a (descend d (tiny_ground ((drains_le f).trans (small x))))

theorem hit_anchor (e : Ray r x) (v : Ray r (anchor x)) : PrimeReach x :=
  (step_iff (edge e)).mp (reach_ground (.cons (edge v) (tiny_ground (small x))))

def Fans := ∀ x, Root x → ∃ r, Ray r x ∧ Ray r (anchor x)

theorem fan_connects (p : Fans) (x : ℕ) : PrimeReach x := by
  obtain ⟨m,d,z⟩ := terminal_path x
  have t : PrimeReach m := by
    by_cases b : m ≤ 3
    · exact reach_ground (tiny_ground b)
    have h : 2 < m := by omega
    have n : ¬Split m := by
      intro v
      obtain ⟨y,k⟩ := (split_iff h).mp v
      exact z _ k
    obtain ⟨r,u,v⟩ := p m ⟨h,n⟩
    exact hit_anchor u v
  exact travel (subpath le_rfl d) t

theorem reduction (p : Fans) :
    (BinaryGoldbach ↔ ParallelogramRigidity) ↔ BinaryGoldbach := by
  have t : ParallelogramRigidity := rigidity_iff_reach.mpr (fan_connects p)
  tauto

end Xinghan.Near
