import FifteenWindowAnswer

/-!
换一人时的真实收费。下标从零开始。每次只加一个点，见亮就停。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

abbrev Path := List Faces.Border
abbrev Cycle := List Path

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}

def Good (l : Path) := l.length=5 ∧ Connected l

def steps (l : Path) (i : Nat) : Int :=
  1+dotRow i (l.take 1)+dotRow i (l.take 2)+dotRow i (l.take 3)+dotRow i (l.take 4)

def oneDiff (i : Nat) : Nat :=
  (mixed (faceAt i) .z).toNat+(mixed (faceAt i) .b).toNat+(mixed (faceAt i) .a).toNat

def charge (l : Path) (i j : Nat) : Int := price l+steps l j-steps l i

theorem advance (i : Nat) (l : Path) : 0≤dotRow i l ∧ dotRow i l≤1 := by
  rw [dotRow]
  cases dark l i <;> decide

theorem scope (l : Path) (i : Nat) : 1≤steps l i ∧ steps l i≤5 := by
  have := advance i (l.take 1)
  have := advance i (l.take 2)
  have := advance i (l.take 3)
  have := advance i (l.take 4)
  unfold steps; omega

theorem paid {x : State} (u : x.total=.b) (w : picture x=faceAt i)
    (h : l.length=5) : Prior.walk l x=steps l i := by
  match l with
  | [a,b,c,d,e] =>
    simp only [Prior.walk,steps,dotRow,dark,List.take_succ_cons,List.take_zero,List.all_cons,
      List.all_nil,Bool.and_true,fun t => edge_read t (displays u),w,ite_self,Int.add_zero]
    cases a.read (faceAt i) <;> cases b.read (faceAt i) <;> cases c.read (faceAt i) <;>
      cases d.read (faceAt i) <;> rfl
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at h

theorem seen (a : i<31) : ∃ d : Table,(save d).total=P.b ∧
    ∀ l : Path,l.length=5 → ((execute d (Prior.halt l)).length:Int)=steps l i := by
  obtain ⟨x,u,v⟩ := Census.actual a
  refine ⟨fill x,by rwa [saved],fun l h => ?_⟩
  rw [Prior.observed,saved,paid u v h]

theorem variable_floor (h : Good l) (i j : Nat) : 139≤charge l i j := by
  have := scope l i
  have := scope l j
  have := Census.floor h.2
  unfold charge;omega

end Xinghan.Marked.Listen.Hear.Census.Turn
