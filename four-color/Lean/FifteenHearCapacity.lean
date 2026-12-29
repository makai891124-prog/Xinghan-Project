import FifteenHearSum

/-!
用整数为任一布尔条件下的可行记忆计数。单个三进制数恰好计一次，乘开以后，只有一个可能结果的叶子容量至多为一。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}

abbrev Event := State → Bool

def yes (b : Bool) : Int := if b then 1 else 0

def cards (p : Event) := all fun x => yes (p x)

def delta (i j : P) := yes (decide (i=j))

theorem one_digit (i : P) : tri (delta i)=1 := by cases i <;> rfl

def single (a x : State) := delta a.total x.total *
  (delta a.core x.core * (delta a.first x.first * (delta a.second x.second * delta a.third x.third)))

theorem one_full (x : State) : all (single x)=1 := by
  unfold all
  have f (r : P) : four r (single x)=delta x.total r := by
    have g : four r (single x) =
        four r (fun v => delta x.total r *
        (delta x.core v.core * (delta x.first v.first *
        (delta x.second v.second * delta x.third v.third)))) := rfl
    rw [g,four_scale,four_prod,one_digit,one_digit,one_digit,one_digit]
    simp
  simp only [f,one_digit]

theorem all_step {f g : Fn} (h : ∀ x,f x≤g x) : all f ≤ all g :=
  tri_step fun r => four_step r fun x _ => h x

theorem lonely (p : Event) (u : ∀ x y,p x=true → p y=true → x=y) : cards p≤1 := by
  by_cases a : ∃ x, p x=true
  · obtain ⟨x,v⟩ := a
    rw [cards,← one_full x]
    apply all_step
    intro y
    by_cases t : p y=true
    · rw [u _ _ t v]
      simp [single,delta,yes,v]
    have nz (i j : P) : 0≤delta i j := by cases i <;> cases j <;> decide
    simp only [yes,t,single]
    exact Int.mul_nonneg (nz ..) (Int.mul_nonneg (nz ..)
      (Int.mul_nonneg (nz ..) (Int.mul_nonneg (nz ..) (nz ..))))
  have h : (fun x => yes (p x))=(fun _ => (0:Int)) := by
    funext x
    have n : ¬p x=true := fun l => a ⟨x,l⟩
    simp [yes,n]
  rw [cards,h]
  decide

def branch (p : Event) (q : State) (b : Bool) : Event :=
  fun x => p x && decide (lamp q x=b)

theorem divided (p : Event) (q : State) :
    cards p=cards (branch p q false)+cards (branch p q true) := by
  unfold cards
  rw [← all_add]
  apply congrArg all
  funext x
  simp only [branch]
  cases p x <;> cases lamp q x <;> rfl

end Xinghan.Marked.Listen.Hear
