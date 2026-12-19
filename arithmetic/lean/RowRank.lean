import TwinFinal

namespace Xinghan.PrimeRows
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate Finset
open scoped Classical

variable {p q r m x y a b t N : ℕ}

/-- Both primes may coincide.  The order bound is strict. -/
def Prior (p n : ℕ) : Prop :=
  ∃ a b : ℕ, 3 ≤ b ∧ b ≤ a ∧ a < p ∧ a.Prime ∧ b.Prime ∧ (n=a+b ∨ n=a-b)

def Incident (x y : ℕ) : Prop := Ray x y ∨ Ray y x

theorem Incident.flip (h : Incident x y) : Incident y x := Or.symm h

theorem Incident.row (h : Incident x y) : (x+y).Prime := by
  rcases h with a|a
  · exact a.2.1
  · rw [add_comm]; exact a.2.1

theorem Incident.lift (h : Incident x y) (l : x+y ≤ N) : Link N x y := by
  rcases h with a|a
  · have := a.1
    exact .down ((ray_iff (by omega : 2 < x)).mp a) (by omega) .stop
  · have := a.1
    exact .up ((ray_iff (by omega : 2 < y)).mp a) (by omega) .stop

theorem prior_iff : Prior p (2*x) ↔ ∃ y, Incident x y ∧ x+y < p := by
  constructor
  · rintro ⟨a,b,l,u,c,h,k,d⟩
    have oa := h.eq_two_or_odd.resolve_left (by omega)
    have ob := k.eq_two_or_odd.resolve_left (by omega)
    have e := (ray_iff (by omega : 2 < (a+b)/2)).mpr (Fall.pair a b h k u oa ob)
    rcases d with d|d
    · rw [show x=(a+b)/2 by omega]
      exact ⟨_,Or.inl e,by omega⟩
    rw [show x=(a-b)/2 by omega]
    exact ⟨_,Or.inr e,by omega⟩
  rintro ⟨y,e,d⟩
  rcases e with ⟨l,h,k⟩|⟨l,h,k⟩
  · exact ⟨x+y,x-y,by omega,by omega,d,h,k,Or.inl (by omega)⟩
  exact ⟨y+x,y-x,by omega,by omega,by omega,h,k,Or.inr (by omega)⟩

/-- Distinct edges with the same large prime cannot share an endpoint. -/
theorem matching (a : x+y=p) (b : x+t=p) : y=t := by omega

theorem edge (h : Ray r m) : Fall r m := by
  have := h.1
  exact (ray_iff (by omega : 2 < r)).mp h

def First (r m : ℕ) : Prop := 2 < m ∧ Ray r m ∧ ¬Prior (r+m) (2*m)
def Birth (r m : ℕ) : Prop := First r m ∧ ¬Prior (r+m) (2*r)
def Immediate (r m : ℕ) : Prop := First r m ∧ Prior (r+m) (2*r)
def Alone (m : ℕ) : Prop := Root m ∧ ¬Diff m

theorem first_iff :
    First r m ↔ Root m ∧ Ray r m ∧ ∀ z, Ray z m → r ≤ z := by
  rw [First,prior_iff]
  constructor
  · rintro ⟨l,h,n⟩
    have a := h.1
    refine ⟨⟨l,?_⟩,h,fun z f => le_of_not_gt fun b => n ⟨z,.inr f,by omega⟩⟩
    intro k
    obtain ⟨z,e⟩ := (split_iff l).mp k
    have := e.lt
    exact n ⟨z,.inl ((ray_iff l).mpr e),by omega⟩
  rintro ⟨⟨l,n⟩,h,u⟩
  refine ⟨l,h,?_⟩
  rintro ⟨z,e,d⟩
  rcases e with f|f
  · exact n ((split_iff l).mpr ⟨z,edge f⟩)
  have := u z f
  omega

theorem First.root (h : First r m) : Root m := (first_iff.mp h).1

theorem First.unique (h : First r m) (k : First x m) : r=x :=
  le_antisymm ((first_iff.mp h).2.2 _ k.2.1) ((first_iff.mp k).2.2 _ h.2.1)

theorem prior_upper (e : Ray r m) :
    Prior (r+m) (2*r) ↔ ∃ y < m, Ray r y := by
  rw [prior_iff]
  have := e.1
  constructor
  · rintro ⟨y,f,a⟩
    rcases f with f|f
    · exact ⟨y,by omega,f⟩
    have := f.1
    omega
  rintro ⟨y,k,f⟩
  exact ⟨y,.inl f,by omega⟩

theorem birth_iff :
    Birth r m ↔ First r m ∧ ∀ y, Ray r y → m ≤ y := by
  unfold Birth
  apply and_congr_right
  intro h
  rw [prior_upper h.2.1]
  constructor
  · exact fun n y f => le_of_not_gt fun a => n ⟨y,a,f⟩
  rintro u ⟨y,l,f⟩
  exact l.not_ge (u _ f)

theorem Birth.unique (h : Birth r m) (k : Birth r y) : m=y :=
  le_antisymm ((birth_iff.mp h).2 _ k.1.2.1) ((birth_iff.mp k).2 _ h.1.2.1)

theorem isolated (h : Alone m) : ¬PrimeReach m := by
  rintro z
  obtain ⟨B,i⟩ := reach_iff.mp z
  obtain ⟨q,hq,l,hp,_,_⟩ := overshoot i h.1.1 h.1.2
  exact h.2 ((actual_diff h.1.1).mpr ⟨q,l,hq,by rwa [add_comm]⟩)

theorem root_options (h : Root m) :
    Alone m ∨ ∃ r, Birth r m ∨ Immediate r m := by
  by_cases a : Diff m
  · have can : ∃ r, Ray r m := by
      obtain ⟨q,k⟩ := (actual_diff h.1).mp a
      have := k.1
      exact ⟨m+q,(ray_iff (by omega : 2 < m+q)).mpr (shift_edge k)⟩
    have f := first_iff.mpr (And.intro h (And.intro (Nat.find_spec can)
      (fun z u => Nat.find_min' can u)))
    exact Or.inr ⟨_,(em (Prior (Nat.find can+m) (2*Nat.find can))).elim
      (fun k => .inr ⟨f,k⟩) (fun k => .inl ⟨f,k⟩)⟩
  exact .inl ⟨h,a⟩

end Xinghan.PrimeRows

