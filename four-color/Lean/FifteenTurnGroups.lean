import FifteenTurnProbe

/-!
两组各六张的完整答卷。第一组只翻一个面。第二组把六面切成两条三点路。每次至多碰到两个新面。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Turn

open Faces Q Tree Mean Floor
variable {e t a b c : Border} {i j n m k : Nat} {l r : Path} {L R : Cycle} {v w : Face}

def singles (f : Nat → Int) := f 0+f 1+f 3+f 7+f 15+f 30

def chains (f : Nat → Int) := f 6+f 13+f 21+f 24+f 25+f 27

def singleCount (l : Path) := singles (fun i => dotRow i l)
def chainCount (l : Path) := chains (fun i => dotRow i l)

theorem first_line (e : Border) : singleCount [e]=4 ∧ chainCount [e]=2 := by
  obtain ⟨m,x,y⟩ := e
  cases m <;> cases x <;> cases y <;> exact ⟨rfl,rfl⟩

theorem no_negative (l : Path) : 0≤singleCount l := by
  simp only [singleCount,singles]
  have := advance 0 l
  have := advance 1 l
  have := advance 3 l
  have := advance 7 l
  have := advance 15 l
  have := advance 30 l
  omega

theorem shrink (i : Nat) (l r : Path) :
    dotRow i l+dotRow i r-1≤dotRow i (l++r) ∧ dotRow i (l++r)≤dotRow i l := by
  have h : dark (l++r) i=(dark l i && dark r i) := by simp [dark]
  simp only [dotRow,h]
  cases dark l i <;> cases dark r i <;> decide

theorem lose_two (l : Path) (e : Border) : singleCount l-2≤singleCount (l++[e]) := by
  have := (first_line e).1
  simp only [singleCount,singles] at *
  have := (shrink 0 l [e]).1
  have := (shrink 1 l [e]).1
  have := (shrink 3 l [e]).1
  have := (shrink 7 l [e]).1
  have := (shrink 15 l [e]).1
  have := (shrink 30 l [e]).1
  omega

theorem decreasing (l r : Path) : chainCount (l++r)≤chainCount l := by
  simp only [chainCount,chains]
  have := (shrink 6 l r).2
  have := (shrink 13 l r).2
  have := (shrink 21 l r).2
  have := (shrink 24 l r).2
  have := (shrink 25 l r).2
  have := (shrink 27 l r).2
  omega

end Xinghan.Marked.Listen.Hear.Census.Turn
