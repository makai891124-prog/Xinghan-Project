import SixStates
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

namespace Ninth.Roll

abbrev Bits (b : ℕ) := Fin b → Bool

/-- No other side channel crosses the cut. -/
def Fits (X : Type) (b : ℕ) : Prop :=
  ∃ f : X → Bits b, ∃ g : Bits b → X, Function.LeftInverse g f

theorem register (X : Type) [Fintype X] [Nonempty X] (b : ℕ) :
    Fits X b ↔ Fintype.card X ≤ 2^b := by
  classical
  have eb : Fintype.card (Bits b) = 2^b := by simp [Bits]
  rw [← eb]
  constructor
  · rintro ⟨f,g,h⟩
    exact Fintype.card_le_of_injective f h.injective
  · intro h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
    exact ⟨f,_,Function.leftInverse_invFun f.injective⟩

def width (A B : ℕ) (q : State) : ℕ := if small q then B else A
abbrev Jobs (A B : ℕ) := (q : State) × Fin (width A B q)

theorem jobs_count (A B : ℕ) : Fintype.card (Jobs A B) = 4*A+2*B := by
  rw [Fintype.card_sigma, Fintype.sum_prod_type,Fintype.sum_bool,
      Fintype.sum_option,Fintype.sum_option,Fintype.sum_bool,Fintype.sum_bool]
  simp [width,small]
  ring

theorem joint_register (A B b : ℕ) (ha : 0 < A) :
    Fits (Jobs A B) b ↔ 4*A+2*B ≤ 2^b := by
  have : Nonempty (Jobs A B) := ⟨⟨(false,none),⟨0,ha⟩⟩⟩
  rw [register, jobs_count]

theorem two_copies :
    Fits (Jobs 5 5) 5 ∧ ¬ Fits (Jobs 7 3) 5 ∧ Fits (Jobs 7 3) 6 := by
  simp [joint_register]

theorem same_size_two_cuts (X : Type) [Fintype X] [Nonempty X]
    (Y : Type) [Fintype Y] [Nonempty Y] (b : ℕ) :
    Fits X b ∧ Fits Y b ↔ max (Fintype.card X) (Fintype.card Y) ≤ 2^b := by
  rw [register,register,max_le_iff]

theorem independent (X : Type) [Fintype X] [Nonempty X]
    (Y : Type) [Fintype Y] [Nonempty Y] (b : ℕ) :
    Fits (X × Y) b ↔ Fintype.card X * Fintype.card Y ≤ 2^b := by
  rw [register,Fintype.card_prod]

theorem irreversible : ¬Function.Injective (fun q => move q false) := by
  intro h
  have hh := h (a₁ := (false,none)) (a₂ := (false,some true)) rfl
  contradiction

theorem ready {A B : ℕ} (h : B ≤ A) (q : State) (d : Bool) :
    (if predict q = d then B else A) ≤ width A B (move q d) := by
  unfold width
  split
  · rename_i he
    split <;> omega
  rename_i he
  have hz : small (move q d) ≠ true := fun e => he (cheap_only q d e)
  simp [hz]

theorem sharp {A B : ℕ} (q : State) :
    ∃ r : State, move r q.1 = q ∧
      (if predict r = q.1 then B else A) = width A B q := by
  cases hq : small q
  · obtain ⟨r,hr,hn,_⟩ := expensive_witness q hq
    exact ⟨r,hr, by simp [width,hq,hn]⟩
  · have hr : move (!q.1, none) q.1 = q := by
      rcases q with ⟨c,_|a⟩
      · contradiction
      cases c <;> cases a <;> first | rfl | contradiction
    refine ⟨_,hr,?_⟩
    have he := cheap_only (!q.1,none) q.1 (by rw [hr];exact hq)
    simp [width,hq,he]

/-- A bank with no distinguishing observations outside it can be padded at will. -/
theorem padding (X : Type) [Fintype X] [Nonempty X] (b : ℕ) (h : Fits X b) :
    Fits X (b+1) := by
  rw [register] at *
  exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

end Ninth.Roll
