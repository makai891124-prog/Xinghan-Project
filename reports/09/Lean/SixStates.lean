import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-! A rolling window. true is the positive sign. No restriction on the guess at a tie. -/
namespace Ninth.Roll

abbrev Triple := Bool × Bool × Bool
abbrev State := Bool × Option Bool

def shift (t : Triple) (d : Bool) : Triple := (t.2.1,t.2.2,d)
def ok (t : Triple) (guess : Bool) : Prop :=
  t.2.1 ≠ t.2.2 → guess = (t.1 == t.2.1)

def live (t : Triple) : State := (t.2.2,if t.2.1 = t.2.2 then none else some t.1)
def move (q : State) (d : Bool) : State :=
  (d, if q.1 = d then none else some (if q.2.isSome then !q.1 else q.1))
def predict (q : State) : Bool :=
  match q.2 with
  | none => !q.1
  | some a => a == !q.1

theorem runs (t : Triple) (d : Bool) :
    move (live t) d = live (shift t d) ∧ ok t (predict (live t)) := by
  rcases t with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [ok,live,move,predict,shift]

theorem states : Fintype.card State = 6 := by simp [State]

def rep (q : State) : Triple :=
  match q.2 with
  | none => (false,q.1,q.1)
  | some a => (a,!q.1,q.1)

theorem represents (q : State) : live (rep q) = q := by
  rcases q with ⟨c,_|a⟩ <;> cases c <;> rfl

private theorem separate (x y : Triple)
    (h0 : ∃ z, ok x z ∧ ok y z)
    (h1 : ∀ d, ∃ z, ok (shift x d) z ∧ ok (shift y d) z)
    (h2 : ∃ z, ok (shift (shift x false) true) z ∧ ok (shift (shift y false) true) z) :
    live x = live y := by
  rcases x with ⟨a,b,c⟩
  rcases y with ⟨a',b',c'⟩
  obtain ⟨z,hx,hy⟩ := h2
  have hc : c = c' := by
    simp [ok,shift] at hx hy
    cases c <;> cases c' <;> simp_all
  subst c'
  obtain ⟨w,hx1,hy1⟩ := h1 (!c)
  have hb : b = b' := by
    cases c <;> cases b <;> cases b' <;> simp_all [shift,ok]
  subst b'
  obtain ⟨v,hx0,hy0⟩ := h0
  cases a <;> cases a' <;> cases b <;> cases c <;> simp_all [ok,live]

/-- The implementation may depend on older inputs, even in its choice at ties. -/
theorem minimum {M : Type} [Fintype M] (step : M → Bool → M) (out : M → Bool)
    (s : Triple → M) (h0 : ∀ t, ok t (out (s t)))
    (h1 : ∀ t d, ok (shift t d) (out (step (s t) d)))
    (h2 : ∀ t, ok (shift (shift t false) true) (out (step (step (s t) false) true))) :
    6 ≤ Fintype.card M := by
  rw [← states]
  apply Fintype.card_le_of_injective (s ∘ rep)
  intro q q' e
  change s (rep q) = s (rep q') at e
  have hh : live (rep q) = live (rep q') := by
    apply separate
    · exact ⟨_,h0 _,by rw [e]; exact h0 _⟩
    · intro d
      exact ⟨_,h1 _ d,by rw [e]; exact h1 _ d⟩
    exact ⟨_,h2 _,by rw [e]; exact h2 _⟩
  simpa only [represents] using hh

def small (q : State) : Bool := q.2 == some (!q.1)

theorem cheap_only (q : State) (d : Bool) :
    small (move q d) = true → predict q = d := by
  rcases q with ⟨c,_|a⟩
  · cases c <;> cases d <;> decide
  cases c <;> cases a <;> cases d <;> decide

theorem expensive_witness (q : State) (h : small q = false) :
    ∃ r : State, move r q.1 = q ∧ predict r ≠ q.1 ∧ r.2 ≠ none := by
  rcases q with ⟨c,_|a⟩
  · cases c
    · exact ⟨(false,some true),rfl,by decide,by decide⟩
    exact ⟨(true,some true),rfl,by decide,by decide⟩
  cases c <;> cases a <;> first | contradiction | exact ⟨(true,some false),rfl,by decide,by decide⟩ | exact ⟨(false,some false),rfl,by decide,by decide⟩

end Ninth.Roll
