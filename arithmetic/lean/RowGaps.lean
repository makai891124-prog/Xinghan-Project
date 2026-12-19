import RowBridge

namespace Xinghan.PrimeRows
open PrimeStep PeakDescent Orbit Absorb GapLift TwinGate Finset
open scoped Classical

variable {p q r m x y a b t N : ℕ}

/-- A prime earlier than p. -/
def Old (p a : ℕ) := 3 ≤ a ∧ a < p ∧ a.Prime
def Lower (p q : ℕ) := ∃ d, 0 < d ∧ Old p (p-d) ∧ (Old p (q-d) ∨ Old p (d-q))
def Upper (p q : ℕ) := ∃ d, 0 < d ∧ Old p (p-d) ∧ Old p (q+d)

theorem old_sum (u : Old p a) (v : Old p b) : Prior p (a+b) := by
  rcases le_total b a with h|h
  · exact ⟨a,b,v.1,h,u.2.1,u.2.2,v.2.2,.inl rfl⟩
  exact ⟨b,a,u.1,h,v.2.1,v.2.2,u.2.2,.inl (by omega)⟩

theorem upper_iff : Prior p (p+q) ↔ Upper p q := by
  constructor
  · rintro ⟨a,b,l,h,k,x,y,e⟩
    refine ⟨p-a,by omega,?_,?_⟩
    · rw [show p-(p-a)=a by omega]
      exact ⟨by omega,k,x⟩
    rw [show q+(p-a)=b by omega]
    exact ⟨l,by omega,y⟩
  rintro ⟨d,t,u,v⟩
  have := u.1
  rw [show p+q=(p-d)+(q+d) by omega]
  exact old_sum u v

theorem lower_iff (k : q ≤ p) : Prior p (p-q) ↔ Lower p q := by
  constructor
  · rintro ⟨a,b,l,h,c,x,y,e⟩
    refine ⟨p-a,by omega,?_,?_⟩
    · rw [show p-(p-a)=a by omega]
      exact ⟨by omega,c,x⟩
    rcases e with e|e
    · right
      rw [show p-a-q=b by omega]
      exact ⟨l,by omega,y⟩
    left
    rw [show q-(p-a)=b by omega]
    exact ⟨l,by omega,y⟩
  rintro ⟨d,t,u,v|v⟩
  · have := u.1
    have := v.1
    exact ⟨p-d,q-d,v.1,by omega,u.2.1,u.2.2,v.2.2,.inr (by omega)⟩
  have := u.1
  have := v.1
  rw [show p-q=(p-d)+(d-q) by omega]
  exact old_sum u v

theorem gaps (k : 2 < m) (e : Ray r m) :
    Birth r m ↔ ¬Lower (r+m) (r-m) ∧ ¬Upper (r+m) (r-m) := by
  have := e.1
  rw [←lower_iff (by omega : r-m ≤ r+m),←upper_iff,
    show r+m-(r-m)=2*m by omega,show r+m+(r-m)=2*r by omega]
  exact ⟨fun h => ⟨h.1.2.2,h.2⟩,fun h => ⟨⟨k,e,h.1⟩,h.2⟩⟩

theorem at_first (k : 2 < m) (e : Ray r m) :
    Immediate r m ↔ ¬Lower (r+m) (r-m) ∧ Upper (r+m) (r-m) := by
  have := e.1
  rw [←lower_iff (by omega : r-m ≤ r+m),←upper_iff,
    show r+m-(r-m)=2*m by omega,show r+m+(r-m)=2*r by omega]
  exact ⟨fun h => ⟨h.1.2.2,h.2⟩,fun h => ⟨⟨k,e,h.1⟩,h.2⟩⟩

/-- Test each genuine prime spacing at p against both sides of q. -/
theorem forbidden (h : Birth r m) (a : 0 < t) (g : Old (r+m) (r+m-t)) :
    ¬Old (r+m) (r-m+t) ∧ ¬Old (r+m) (r-m-t) ∧ ¬Old (r+m) (t-(r-m)) := by
  obtain ⟨b,c⟩ := (gaps h.1.1 h.1.2.1).mp h
  exact ⟨fun v => c ⟨t,a,g,v⟩,fun v => b ⟨t,a,g,.inl v⟩,fun v => b ⟨t,a,g,.inr v⟩⟩

/-- Substituting p-d=q in the lower gap test rules out |p-2q|. -/
theorem reflected (h : Birth r m) :
    ¬Old (r+m) ((r-m)-2*m) ∧ ¬Old (r+m) (2*m-(r-m)) := by
  obtain ⟨l,_,k⟩ := h.1.2.1
  have u := h.1.1
  have g : Old (r+m) (r+m-2*m) := by
    rw [show r+m-2*m=r-m by omega]
    exact ⟨by omega,by omega,k⟩
  exact (forbidden h (by omega) g).2

theorem mod_three (a : 3 < p) (b : 3 < q) (d : 3 < p-t)
    (u : p.Prime) (v : q.Prime) (w : (p-t).Prime) (i : t%3 ≠ 0) :
    ((q+t)%3=0 ↔ p%3=q%3) ∧ (q%3=t%3 ↔ (p+q)%3=0) := by
  have non (x : ℕ) (l : 3 < x) (k : x.Prime) : x%3 ≠ 0 := by
    intro h
    have j := (Nat.dvd_prime k).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have A := non p a u
  have B := non q b v
  have D := non _ d w
  have pp : p%3=1 ∨ p%3=2 := by omega
  have qq : q%3=1 ∨ q%3=2 := by omega
  have tt : t%3=1 ∨ t%3=2 := by omega
  have nt : p%3 ≠ t%3 := by
    intro e
    have g : (p-t+t)%3=p%3 := by rw [Nat.sub_add_cancel (by omega : t ≤ p)]
    rw [Nat.add_mod,e] at g
    have dd : (p-t)%3=1 ∨ (p-t)%3=2 := by omega
    rcases dd with dd|dd <;> rcases tt with tt|tt <;> rw [dd,tt] at g <;> contradiction
  rw [Nat.add_mod q t,Nat.add_mod p q]
  rcases pp with pp|pp <;> rcases qq with qq|qq <;> rcases tt with tt|tt <;>
    simp [pp,qq,tt] at nt ⊢

end Xinghan.PrimeRows

