import PowerFlight

namespace Xinghan.Flight
open Surgery CutRange HardCluster Filter Finset
open scoped Classical

/-- Members of a type have the same parity and the same divisibility by 3. -/
def Same (x y : ℕ) := x%2 = y%2 ∧ (x%3 = 0 ↔ y%3 = 0)

def Plain (x y : ℕ) := y+3 < x ∧ (x+y).Prime ∧ (x-y).Prime

variable {x y r s u v t X a b d : ℕ}
theorem basic (e : Plain x y) : Edge Nat.Prime x y :=
  .inr ⟨e.1.le,e.2⟩

theorem units {p : ℕ} (h : p.Prime) (g : 3 < p) : p%2 = 1 ∧ p%3 ≠ 0 := by
  refine ⟨h.eq_two_or_odd.resolve_left (by omega),?_⟩
  intro e
  have d := (Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero e : 3 ∣ p)
  omega

theorem complement (h : Plain x y) : x%2 ≠ y%2 ∧ (x%3 = 0 ↔ y%3 ≠ 0) := by
  obtain ⟨k,p,q⟩ := h
  obtain ⟨i,j⟩ := units p (by omega)
  obtain ⟨l,m⟩ := units q (by omega)
  constructor
  · rw [Nat.add_mod] at i
    omega
  · generalize hq : x-y = z at *
    have eq : x = z + y := by omega
    subst x
    rw [Nat.add_mod,Nat.add_mod z y] at j
    rw [Nat.add_mod]
    have hz := Nat.mod_lt z (by decide : 0 < 3)
    have hy := Nat.mod_lt y (by decide : 0 < 3)
    generalize z%3 = a at *
    generalize y%3 = b at *
    interval_cases a <;> interval_cases b <;> norm_num at *

theorem same_peak (h : Plain r x) (k : Plain r y) : Same x y := by
  have := complement h
  have := complement k
  unfold Same
  omega

theorem same_pair (h : Plain x s) (k : Plain v y) (f : Same x y) : Same s v := by
  have := complement h
  have := complement k
  unfold Same at *
  omega

def High (X a x : ℕ) := Enough (Plain x) (32*X) a
def Low (X b t : ℕ) := Enough (fun v => Plain v t) (4*X) b

/-- A four-prime rectangle test. The two subsets can be chosen after X.
There is no fixed difference condition in this analytic input. -/
def Rect (X a b : ℕ) :=
  ∀ S T : ℕ → Prop, Enough S (32*X) a → Enough T (4*X) b →
    (∀ s ∈ band (32*X), S s → ∀ v ∈ band (4*X), T v → Same s v) →
    ∃ s ∈ band (32*X), S s ∧ ∃ v ∈ band (4*X), T v ∧
      ∃ u ∈ band (12*X), Plain s u ∧ Plain u v

theorem four (g : Rect X a b) (h : High X a x) (k : Low X b t)
    (f : Same x t) : Ends Nat.Prime t 4 x := by
  obtain ⟨s,_,j,v,_,w,u,_,p,q⟩ := g _ _ h k
    (fun _ _ i _ _ l => same_pair i l f)
  exact .step (basic j) (.step (basic p) (.step (basic q) (.step (basic w) (.hit rfl))))

theorem square_fan (g : Rect X a b) (k : Low X b t) (f : Same x t) :
    ∀ y, Plain r x → Plain r y → High X a y → Ends Nat.Prime t 4 y := by
  intro y p q h
  have st := same_peak q p
  exact four g h k ⟨st.1.trans f.1,st.2.trans f.2⟩

/-- A test on a single low level: each of the four types occurs sufficiently
often among vertices descending to t in at most d steps. -/
def Dock (X b t d : ℕ) :=
  ∀ c : ℕ, Enough (fun v => Same c v ∧ Ends Nat.Prime t d v) (4*X) b

theorem universal (g : Rect X a b) (h : High X a x) (dock : Dock X b t d) :
    Ends Nat.Prime t (d+3) x := by
  obtain ⟨s,_,j,v,_,⟨_,w⟩,u,_,p,q⟩ := g _ _ h (dock (if x%3 = 0 then (if x%2=0 then 1 else 4) else (if x%2=0 then 3 else 0)))
    (by
      intro s _ i v _ l
      have k := complement i
      have c := l.1
      unfold Same at *
      split at c <;> split at c <;> norm_num at c <;> omega)
  exact .step (basic j) (.step (basic p) (.step (basic q) w))

theorem joint (g : Rect X a b) (h : High X a x) (k : High X a y)
    (dock : Dock X b t d) :
    Drop Nat.Prime x t ∧ Drop Nat.Prime y t :=
  ⟨realize (universal g h dock),realize (universal g k dock)⟩

end Xinghan.Flight
