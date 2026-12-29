import FifteenRibbonSum
import FifteenRecallSize

/-!
一条环上按次序读出与之相接的匹配边，但暂不要求这些值相等。无解是 none，沿边走和回到原处使用同一个局部条件。
-/
namespace Xinghan.Marked.Mirror

open Q

variable {i j c x y k t : P} {s r u v w : List P}

/-- Current and next rim entries plus the joining edge must sum to zero in Q. -/
def turn (i x : P) : Option P :=
  if x=i then none else some (-(i+x))

def run : List P → P → Option P
  | [], x => some x
  | i::s, x => (turn i x).bind (run s)

def Returns (s : List P) : Prop := ∃ x, run s x=some x

def Same (s r : List P) : Prop := ∀ u, Returns (s++u) ↔ Returns (r++u)

theorem turn_add : turn i x=some y ↔ exp x + exp i=exp y := by
  cases i <;> cases x <;> cases y <;> decide

theorem back : turn i x=some y ↔ turn i y=some x := by
  cases i <;> cases x <;> cases y <;> decide

theorem pass (i x : P) : turn i x=none ↔ x=i := by
  simp [turn]

theorem made : run (i::s) x=some y ↔ ∃ k, turn i x=some k ∧ run s k=some y := by
  simp [run,Option.bind_eq_some_iff]

theorem append (s r : List P) (x : P) :
    run (s++r) x=(run s x).bind (run r) := by
  induction s generalizing x with
  | nil => rfl
  | cons i s ih =>
    rw [List.cons_append,run,run]
    cases h : turn i x with
    | none => rfl
    | some y => exact ih y

theorem chain : run (s++r) x=some y ↔ ∃ k, run s x=some k ∧ run r k=some y := by
  rw [append,Option.bind_eq_some_iff]

theorem backwards : run s x=some y ↔ run s.reverse y=some x := by
  induction s generalizing x with
  | nil => simp [run,eq_comm]
  | cons i s ih =>
    rw [made,List.reverse_cons,chain]
    apply exists_congr
    intro k
    rw [back,ih,and_comm]
    simp [run]

theorem rotate : Returns (s++r) ↔ Returns (r++s) := by
  constructor <;> rintro ⟨x,h⟩ <;> obtain ⟨y,k,l⟩ := chain.mp h <;>
    exact ⟨y,chain.mpr ⟨x,l,k⟩⟩

theorem reverse_ok : Returns s.reverse ↔ Returns s :=
  ⟨fun ⟨x,h⟩ => ⟨x,backwards.mpr h⟩,fun ⟨x,h⟩ => ⟨x,backwards.mp h⟩⟩

end Xinghan.Marked.Mirror
