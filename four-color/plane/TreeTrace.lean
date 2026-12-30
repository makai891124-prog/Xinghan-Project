import TreeLift

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

variable {p q u v x y z : Hue} {s t w : List Hue}

variable {L M N A B C : Shape} {I J K H : Prop}

variable {α : Type} {X Y Z P Q : α} {S W : List α} {E F : List (α × α)}

variable {D : α → Bool} {M : α → Prop} {R : α → α → Prop}

/-- Read the boundary without discarding the interior positions. -/
def adjacentSteps (R : α → α → Prop) (X : α) : List α → α → Prop
  | [],Y => R X Y
  | Z :: S,Y => R X Z ∧ adjacentSteps R Z S Y

lemma append_steps (a : adjacentSteps R X S Z) (b : adjacentSteps R Z W Y) :
    adjacentSteps R X (S ++ Z :: W) Y := by
  induction S generalizing X with
  | nil => exact ⟨a,b⟩
  | cons u s i => exact ⟨a.1,i a.2⟩

lemma steps_valid (k : Layout T X S Y E) (c : complete E R) : adjacentSteps R X S Y := by
  induction k with
  | edge x y => exact c (x,y) (by simp)
  | fork g h i j =>
    obtain ⟨_,u,v⟩ := complete_split.mp c
    exact append_steps (i u) (j v)

lemma zero_start (_a : stays D M X Z) (b : stays D M P Z) (p : D X ≠ D P) (h : ¬ M P) :
    fee D M X Z = 0 := by
  by_cases e : D X = D Z
  · simp [fee,level,e]
  have v : D P = D Z := by
    cases s : D X <;> cases t : D P <;> cases u : D Z <;> simp_all
  simp [fee, (b v).not.mp h]

lemma zero_end (h : adjacentSteps (stays D M) Z S Y) (k : adjacentSteps (stays D M) Z S Q)
    (d : D Y ≠ D Q) (n : ¬ M Q) :
    flux D M Z S Y = flux D M Z S Q := by
  induction S generalizing Z with
  | nil =>
    have a := zero_start (stays_rev h) (stays_rev k) d n
    rw [flux,flux,fee_rev,fee_rev D M Z Q,a]
    simp [fee,n]
  | cons u s i =>
    rw [flux,flux,i h.2 k.2]

theorem fee_balance (k : Layout T X S Y E) (l : Layout U P S Q F)
    (m : complete (E ++ F) (stays D M)) (s : S ≠ [])
    (a : D X ≠ D P) (b : D Y ≠ D Q) (p : ¬ M P) (q : ¬ M Q) :
    fee D M X Y = 0 := by
  obtain ⟨g,h⟩ := complete_join.mp m
  have t := steps_valid k g
  have u := steps_valid l h
  have c := flux_layout k g
  have d := flux_layout l h
  cases S with
  | nil => contradiction
  | cons z w =>
    rw [flux,zero_start t.1 u.1 a p,zero_end t.2 u.2 b q,zero_add] at c
    rw [flux] at d
    simp only [fee,p,false_and,ite_false,zero_add] at d
    exact c.symm.trans d

end Canopy

end Xinghan.Plane
