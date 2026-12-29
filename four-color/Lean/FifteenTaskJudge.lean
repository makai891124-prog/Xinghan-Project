import FifteenTaskAim

/-!
四种判词都有反向保证。问数短缺要求保持问数时无论加多少点都无效，点数短缺则必须存在保持问数可补上的办法。
-/
namespace Xinghan.Marked.Listen.Hear.Task

open Q DASFoundations Tree Faces

variable {x y : State} {s : Physical} {d b : Table} {p : Probe} {n m : Nat}

inductive Ruling
  | works
  | questions
  | dots
  | blind
  deriving Repr, DecidableEq

def openTo : Aim → Bool
  | .memory | .printed | .light | .answers | .both => true
  | .original | .outside | .singles => false

def evaluate (n m : Nat) (goal : Aim) : Ruling :=
  if openTo goal then
    if n<asks goal then .questions
    else if m<cost n goal then .dots
    else .works
  else .blind

def Correct (n m : Nat) (g : Aim) : Ruling → Prop
  | .works => Possible n m g
  | .questions => (∀ d, ¬Possible n d g) ∧ ∃ a d,Possible a d g
  | .dots => (¬Possible n m g) ∧ ∃ d,Possible n d g
  | .blind => ∀ a d, ¬Possible a d g

theorem test (g : Aim) : openTo g=true ↔ Stable g := by cases g <;> simp [openTo,Stable]

theorem says (n m : Nat) (g : Aim) : Correct n m g (evaluate n m g) := by
  unfold evaluate
  split
  next h =>
    have live := (test g).mp h
    split
    next i =>
      refine ⟨?_,asks g,cost (asks g) g,(regions ..).mpr ⟨live,Nat.le_refl _,Nat.le_refl _⟩⟩
      intro d v
      exact Nat.not_le_of_gt i ((regions ..).mp v).2.1
    next u =>
      have h1 := Nat.le_of_not_gt u
      split
      next v =>
        refine ⟨fun f => Nat.not_le_of_gt v ((regions ..).mp f).2.2, cost n g,
          (regions ..).mpr ⟨live,h1,Nat.le_refl _⟩⟩
      next v => exact (regions ..).mpr ⟨live,h1,Nat.le_of_not_gt v⟩
  next h =>
    intro i j v
    exact h ((test g).mpr ((regions ..).mp v).1)

theorem exclusive {g : Aim} {a b : Ruling} (x : Correct n m g a)
    (y : Correct n m g b) : a=b := by
  cases a <;> cases b <;> simp only [Correct] at * <;> grind

theorem certified (n m : Nat) (g : Aim) (a : Ruling) :
    evaluate n m g=a ↔ Correct n m g a :=
  ⟨fun h => h ▸ says n m g, fun h => exclusive (says n m g) h⟩

theorem works_iff (n m : Nat) (g : Aim) :
    evaluate n m g=.works ↔ Possible n m g := certified n m g .works

end Xinghan.Marked.Listen.Hear.Task
