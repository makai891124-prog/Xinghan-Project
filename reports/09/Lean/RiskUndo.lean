import TypicalFeedback
import LibraryBasic
import Packed
import Mathlib.Data.ZMod.Basic

/-! Charged reversibility. A single tick is a permutation when the error bit
is emitted. If every raw input must remain recoverable together with the
endpoint class, the required alphabet is the disjoint sum of actual quotients.
No probabilities enter this universal zero-error task. -/
open Fourth Sixth.Response Seventh.Path Seventh.Turn Ninth.Typical Eighth.Reserve
noncomputable section
namespace Ninth.Risk

abbrev Tick (d : ℕ) := Bool × ZMod (2^d) × Bool

def tick (p : ℝ) (d : ℕ) (x : Tick d) : Tick d :=
  let e := useX p x.1 x.2.2
  (x.2.2, x.2.1 + if e then 1 else 0, e)

def untick (p : ℝ) (d : ℕ) (y : Tick d) : Tick d :=
  (guess p (if y.2.2 then !y.1 else y.1), y.2.1 - if y.2.2 then 1 else 0, y.1)

theorem tick_inverse (p : ℝ) (d : ℕ) :
    Function.LeftInverse (untick p d) (tick p d) ∧
    Function.RightInverse (untick p d) (tick p d) := by
  constructor <;> rintro ⟨s,k,u⟩ <;> by_cases h : 1-p ≤ p <;>
    cases s <;> cases u <;> simp [tick,untick,guess,useX,h]

def tickPerm (p : ℝ) (d : ℕ) : Equiv.Perm (Tick d) :=
  ⟨tick p d, untick p d, (tick_inverse p d).1, (tick_inverse p d).2⟩

theorem discard_error (p : ℝ) (d : ℕ) :
    ¬Function.Injective (fun z => ((tick p d z).1,(tick p d z).2.1)) := by
  have h := (tick_inverse p d).2
  intro hf
  have eq : untick p d (true,0,false) = untick p d (true,0,true) := by
    apply hf
    dsimp only
    rw [h _,h _]
  have e := congrArg (tick p d) eq
  rw [h _,h _] at e
  simp at e

def routed (U V : Op) (p : ℝ) : (n : ℕ) → Bool → Tail n → Op
  | 0, _, _ => 1
  | n+1, b, u =>
    routed U V p n (u 0) (Fin.tail u) * act U V (useX p b (u 0))

private theorem route_pos {U V : Op} (hu : 0 < count U) (hv : 0 < count V)
    (p : ℝ) (n : ℕ) (b : Bool) (t : Tail n) : 0 < count (routed U V p n b t) := by
  induction n generalizing b with
  | zero => simp [routed,Library.count_unit]
  | succ n ih =>
    rw [routed,count_comp]
    exact Nat.mul_pos (ih _ _) (by unfold act; split <;> assumption)

private theorem tail_sum (U V : Op) (p : ℝ) (n : ℕ) (b : Bool) :
    (∑ t : Tail n, count (routed U V p n b t)) = (count U+count V)^n := by
  induction n generalizing b with
  | zero => simp [routed,Library.count_unit]
  | succ n ih =>
    let f (t : Tail (n+1)) := count (routed U V p (n+1) b t)
    have split : (∑ u, f u) =
        (∑ u : Tail n, f (Fin.cons true u)) + (∑ u : Tail n, f (Fin.cons false u)) := by
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,
        Fintype.sum_prod_type,Fintype.sum_bool]
      rfl
    rw [split]
    simp only [f,routed,count_comp,Fin.cons_zero,Fin.tail_cons,← Finset.sum_mul,ih]
    rw [← mul_add,pow_succ]
    cases e : guess p b <;> simp [act,useX,e,add_comm]

abbrev Archive (U V : Op) (p : ℝ) (n : ℕ) :=
  (w : Word n) × (Site ⧸ (routed U V p n w.1 w.2).range)

variable {U V : Op} (hu : 0 < count U) (hv : 0 < count V)
include hu hv

theorem archive_count (p : ℝ) (n : ℕ) :
    Nat.card (Archive U V p n) = 2*(count U+count V)^n := by
  classical
  let F (w : Word n) : Fintype (Site ⧸ (routed U V p n w.1 w.2).range) := by
    let : Finite (Site ⧸ (routed U V p n w.1 w.2).range) :=
      Nat.finite_of_card_ne_zero (route_pos hu hv p n w.1 w.2).ne'
    exact Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
  have ef (w : Word n) : Fintype.card (Site ⧸ (routed U V p n w.1 w.2).range) =
      count (routed U V p n w.1 w.2) := (Nat.card_eq_fintype_card).symm
  simp only [ef,Fintype.sum_prod_type,Fintype.sum_bool,tail_sum,two_mul]

theorem archive_register (p : ℝ) (n d : ℕ) :
    Roll.Fits (Archive U V p n) d ↔ 2*(count U+count V)^n ≤ 2^d := by
  have he := archive_count hu hv p n
  have ha : 0 < Nat.card (Archive U V p n) := by rw [he]; positivity
  let hfin := Nat.finite_of_card_ne_zero ha.ne'
  let hft := Fintype.ofFinite (Archive U V p n)
  let : Nonempty (Archive U V p n) :=
    ⟨⟨(false,fun _ => false),0⟩⟩
  rw [Roll.register,← Nat.card_eq_fintype_card,he]

omit hu hv in
theorem raw_register (n d : ℕ) :
    Roll.Fits (Word n) d ↔ 2*2^n ≤ 2^d := by
  rw [Roll.register]
  simp [Word,Tail]

theorem equal_budget {X Y : Op} (hx : 0 < count X) (hy : 0 < count Y)
    (he : count U+count V = count X+count Y) (p q : ℝ) (n d : ℕ) :
    Roll.Fits (Archive U V p n) d ↔ Roll.Fits (Archive X Y q n) d := by
  rw [archive_register hu hv,archive_register hx hy,he]

end Ninth.Risk

