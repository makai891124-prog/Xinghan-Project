import TreeCrossed

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {p q u v x y z : Hue} {s t w : List Hue}

/-- List of strictly interior vertex colours, in a shared linear order.
    Each bracket is the requirement that its endpoint colours differ. -/
inductive Strip : Shape → Hue → List Hue → Hue → Prop where
  | base {x y : Hue} : x ≠ y → Strip leaf x [] y
  | split {l r : Shape} {x z y : Hue} {s t : List Hue} :
      Strip l x s z → Strip r z t y → x ≠ y →
        Strip (fork l r) x (s ++ z :: t) y

lemma strip_ne (k : Strip T x s y) : x ≠ y := by cases k <;> assumption

lemma strip_len (k : Strip T x s y) : s.length = deg T := by
  induction k with
  | base => rfl
  | split _ _ _ i j => rw [List.length_append,List.length_cons,i,j,deg]; omega

def diff (x y : Hue) : Digit :=
  if x.1 = y.1 then 1 else if x.2 = y.2 then 0 else 2

lemma decode_diff : ∀ x y : Hue, x ≠ y → vec x (axis (diff x y)) = y := by decide

lemma arrive : ∀ x : Hue, ∀ a : Digit,
    x ≠ vec x (axis a) ∧ diff x (vec x (axis a)) = a := by decide

lemma diff_triangle (a : x ≠ z) (b : z ≠ y) (c : x ≠ y) :
    diff x z ≠ diff z y ∧ -diff x z - diff z y = diff x y := by
  have h : ∀ x z y : Hue, x ≠ z → z ≠ y → x ≠ y →
      diff x z ≠ diff z y ∧ -diff x z - diff z y = diff x y := by decide
  exact h _ _ _ a b c

def record (x : Hue) : List Hue → Hue → List Digit
  | [], y => [diff x y]
  | z :: s, y => diff x z :: record z s y

lemma record_join (x : Hue) (s : List Hue) (z : Hue) (t : List Hue) (y : Hue) :
    record x (s ++ z :: t) y = record x s z ++ record z t y := by
  induction s generalizing x with
  | nil => rfl
  | cons u s ih => rw [List.cons_append,record,record,List.cons_append,ih]

theorem strip_run (k : Strip T x s y) : Run T (record x s y) (diff x y) := by
  induction k with
  | base => exact .tip _
  | split a b c i j =>
    obtain ⟨e,t⟩ := diff_triangle (strip_ne a) (strip_ne b) c
    rw [record_join,←t]
    exact .join i j e

theorem strip_shared (m : Strip T x s y) (n : Strip U x s y) : shared T U :=
  ⟨_,parses_run.mpr ⟨_,strip_run m⟩,parses_run.mpr ⟨_,strip_run n⟩⟩

end Canopy

end Xinghan.Plane
