import Visibility
import Chronology
import Geodesic

/-! Two different ways of reading the binary answers along a history.
The first accumulates the parity of zero answers. The second uses ordered
X/Z words. Controlled gates or signed amplitudes are additional structure. -/
namespace Helix
open JointCost
variable {X : Type}

def signal (qs : List (Test X)) (x : X) : Int :=
  if (qs.map (fun q => !(q x))).foldr Bool.xor false then -1 else 1

def bias (qs : List (Test X)) (xs : List X) : Int := (xs.map (signal qs)).sum

theorem extend (q : Test X) (qs : List (Test X)) (x : X) :
    signal (q::qs) x = if q x then signal qs x else -signal qs x := by
  unfold signal
  rw [List.map_cons,List.foldr_cons]
  cases q x <;> cases (qs.map (fun q => !(q x))).foldr Bool.xor false <;> rfl

theorem split (q : Test X) (qs : List (Test X)) (xs : List X) :
    bias (q::qs) xs = bias qs (xs.filter q) - bias qs (xs.filter fun x => !(q x)) := by
  induction xs with
  | nil => simp [bias]
  | cons x xs ih =>
    unfold bias at *
    cases e : q x <;> simp [extend,e] <;> omega

/-- On a first contrast, the parity signal retains the full signed variation. -/
theorem amplification {qs : List (Test X)} {xs ys : List X} (h : Minimal qs xs ys) :
    bias qs xs - bias qs ys = (2:Int)^qs.length * gap qs xs ys := by
  induction qs generalizing xs ys with
  | nil =>
    have b (l : List X) : bias [] l = l.length := by
      induction l with
      | nil => rfl
      | cons x l ih =>
        unfold bias at *
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        change 1 + _ = _
        omega
    rw [b,b]
    simp [gap,nil_hit]
  | cons q qs ih =>
    obtain ⟨hp,hn,e⟩ := branch h
    have a := ih hp
    have b := ih hn
    rw [yes_gap] at a
    rw [e,Int.mul_neg] at b
    rw [split,split,List.length_cons,Int.pow_succ,Int.mul_comm _ 2,Int.mul_assoc]
    omega

/-- Rows may be padded by constants and doubled with their complements.
For equal-sized, balanced bags the first change in price is read exactly
by the terminal sign. The factor 2 on the left avoids division. -/
theorem price_signal {qs : List (Test X)} {xs ys : List X}
    (len : xs.length = ys.length)
    (sym : ∀ t : List (Test X), t.Sublist qs →
      gap (t.map Hierarchy.neg) xs ys = gap t xs ys)
    (ne : Hierarchy.price qs xs ≠ Hierarchy.price qs ys)
    (low : ∀ t : List (Test X), t.Sublist qs → t.length < qs.length →
      Hierarchy.price t xs = Hierarchy.price t ys) :
    qs.length % 2 = 0 ∧
    2 * (bias qs xs - bias qs ys) =
    (2:Int)^qs.length * (Hierarchy.price qs ys - Hierarchy.price qs xs) := by
  obtain ⟨m,hk⟩ := Hierarchy.first_even len sym ne low
  have aux : Hierarchy.price qs ys - Hierarchy.price qs xs = 2 * gap qs xs ys := by
    have s := sym _ (.refl _)
    unfold Hierarchy.price at *
    by_cases e : qs.isEmpty = true
    · simp [e] at ne
    · rw [ite_eq_right e,ite_eq_right e]
      unfold gap at s ⊢
      omega
  refine ⟨hk,?_⟩
  rw [aux,amplification m,← Int.mul_assoc,Int.mul_comm 2,Int.mul_assoc]

open Chronology
def letter (x : Bool) : Gate := if x then .Z else .X
def tour (a b c d : Bool) := word [letter a,letter b,letter c,letter d]

def alt (a b c d : Bool) := a = c ∧ b = d ∧ a ≠ b
def negative (h : Lift) := key h = key empty ∧ h.s = true

theorem negative_iff (a b c d : Bool) : negative (tour a b c d) ↔ alt a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [negative,tour,letter,word,
    step,seq,empty,key,alt]

theorem not_closed (a b c d : Bool) :
    key (tour a b c d) ≠ key empty ↔ (a ^^ b ^^ c ^^ d) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem no_negative_iff {Q : Type} (a b c d : Geodesic.Profile Q) :
    (∀ i, ¬ negative (tour (a i) (b i) (c i) (d i))) ↔
    ∃ p, Geodesic.between a p c ∧ Geodesic.between b p d := by
  rw [← Geodesic.diagonal_criterion]
  simp only [negative_iff,alt,Geodesic.alternating,not_exists]

def change (a b : Bool) : Nat := if a = b then 0 else 1
def mixed (a b c d : Bool) : Nat := if a = b ∧ a = c ∧ a = d then 0 else 1
def returnsMinus (a b c d : Bool) : Nat :=
  if decide (key (tour a b c d) = key empty) && (tour a b c d).s then 1 else 0

theorem meter_four (a b c d : Bool) :
    4 * mixed a b c d =
      change a b + change a c + change a d + change b c + change b d + change c d +
        (if a ^^ b ^^ c ^^ d then 1 else 0) ∧
    change a b + change b c + change c d + change d a =
      2 * mixed a b c d + 2 * returnsMinus a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide
end Helix

