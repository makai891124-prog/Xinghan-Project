import FifteenSelectorGate

/-!
即使把原来保留的位与所有被跳过的位置都交给接收端，两条下一步命令也可能完全同像。这里给出精确的局部判据。
-/
namespace Xinghan.Marked.Selector

open Recall
variable {p q r n k l i a b : Nat} {w v t u : History} {x y : Bool}

def ambiguous (p q r : Nat) (w : History) := q*(1+lows r w) ≤ p*width r w

theorem upper (r : Nat) (x : Bool) (w : History) :
    rank r x w ≤ 1+lows r w := by unfold rank; split <;> omega

theorem attains (r : Nat) (w : History) :
    ∃ x, rank r x w=1+lows r w := by
  cases w with
  | nil => exact ⟨false,by simp [rank,lows,jumps]⟩
  | cons x w => exact ⟨!x,by cases x <;> simp [rank,jump]⟩

theorem hidden : showNow p q r x w=none ↔ q*rank r x w≤p*width r w := by
  simp [showNow,keep,Nat.not_lt]

theorem equiv_all : ambiguous p q r w ↔ ∀ x, showNow p q r x w=none := by
  constructor
  · intro h x
    exact hidden.mpr (Nat.le_trans (Nat.mul_le_mul_left q (upper ..)) h)
  intro f
  obtain ⟨u,e⟩ := attains r w
  have a := hidden.mp (f u)
  rwa [e] at a

theorem two : showNow p q r false w=showNow p q r true w ↔ ambiguous p q r w := by
  rw [equiv_all]
  refine ⟨fun h => ?_,fun h => (h false).trans (h true).symm⟩
  unfold showNow at *
  split at h <;> split at h <;> try contradiction
  rename_i x y
  intro b
  cases b
  · exact ite_eq_right x
  exact ite_eq_right y

theorem single (u : ¬ambiguous p q r w)
    (h : showNow p q r x w=showNow p q r y w) : x=y := by
  cases x <;> cases y
  · rfl
  · exact False.elim (u (two.mp h))
  · exact False.elim (u (two.mp h.symm))
  rfl

theorem double_record :
    record p q r (false::w)=record p q r (true::w) ↔ ambiguous p q r w := by
  simp only [record,List.cons.injEq,and_true,two]

theorem distinguish (h : 0<n) (w : History) : ¬Same n (false::w) (true::w) := by
  intro t
  exact Bool.false_ne_true ((branches h (w:=w) (v:=w) (observable rfl)).mp t)

end Xinghan.Marked.Selector
