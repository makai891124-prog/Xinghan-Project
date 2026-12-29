import FifteenHearTwo

/-!
每道题只会使一个总余数组变亮。把全部已问问题按所属组分开，算出一路全灭还能留下多少原图记录。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}

def keep (r : P) (l : List State) := l.filter fun q => decide (q.total=r)

def unlit : List State → Event
  | [], _ => true
  | q::qs, x => (!measure q x) && unlit qs x

theorem extracted (l : List State) (x : State) :
    silent l x = unlit (keep x.total l) x := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    by_cases h : q.total=x.total <;>
      simp [lamp,keep,silent,unlit,h] at ih ⊢ <;> rw [ih]

theorem separated (l : List State) :
    (keep .z l).length+(keep .a l).length+(keep .b l).length=l.length := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    have k (r) : keep r (q::l) = if q.total=r then q::keep r l else keep r l :=
      by simp [keep,List.filter_cons]
    cases h : q.total <;> simp [h,k] <;> omega

def left (r : P) (l : List State) := four r (fun x => yes (unlit l x))

theorem isolated (r : P) (l : List State) :
    four r (fun x => yes (silent l x))=left r (keep r l) := by
  apply Int.le_antisymm <;> apply four_step <;> intro x h <;> simp only [extracted,h,Int.le_refl]

theorem dark_bound (r : P) (l : List State) :
    0≤left r l ∧ (l.length<2 → 41≤left r l) ∧ (l.length=2 → 14≤left r l) := by
  refine ⟨?_,?_⟩
  · have z : four r (fun _ => 0)=0 := rfl
    rw [← z]
    apply four_step
    intro x _
    cases unlit l x <;> decide
  match l with
  | [] => have a : left r []=81 := rfl; simp [a]
  | [q] =>
    have h : left r [q]=41 := by simp [left,unlit,forty_one]
    simp [h]
  | [a,b] =>
    have h : left r [a,b]=four r (meet a b) := by unfold meet; simp [left,unlit]
    simp [h,fourteen]
  | _::_::_::_ => simp; omega

end Xinghan.Marked.Listen.Hear
