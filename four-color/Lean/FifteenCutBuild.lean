import FifteenCutStock

/-!
安排一次只能从指定值出发的步骤，其余列安排成若干圈。能从 0 上升时把 1 处的小圈放在下降前。如果只能从 1 锁定，就把需要 2 的列插在最高处。
-/
namespace Xinghan.Marked.Cut

open Wheel

def onlyFrom (s : Strip) (i j : Nat) := ∀ k, flow s k=if k=i then some j else none

theorem close_loop {s v : Strip} {i j : Nat} (h : i≤2)
    (a : onlyFrom s i j) (b : flow v j=some i) : solo (s++v)=1 := by
  refine point_indicator h (by simp [flow_join,a i,b]) ?_
  intro k q
  by_cases l : k=i
  · exact l
  simp [flow_join,a k,l] at q

theorem cropped (s : Strip) (i j : Nat)
    (u : ∀ k≤2, flow s k=if k=i then some j else none) (a : s≠[]) (h : i≤2) :
    onlyFrom s i j := by
  intro k
  by_cases b : k≤2
  · exact u _ b
  rw [ite_eq_right (by omega)]
  obtain ⟨⟨d,r⟩,t,rfl⟩ := List.exists_cons_of_ne_nil a
  rw [flow]
  cases e : advance r (d+k) with
  | none => rfl
  | some v =>
    obtain ⟨o,w,_⟩ := (rule ..).mp e
    omega

theorem up (s : Strip) (u : s=[C] ∨ s=[F,A] ∨ s=[H,A]) :
    onlyFrom s 0 1 := by
  apply cropped _ _ _ _ _ (by decide)
  · intro k h
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;>
      rcases u with rfl|rfl|rfl <;> rfl
  rcases u with rfl|rfl|rfl <;> simp

def winning (s : Strip) := ∃ v : Strip, s.Perm v ∧ solo v=1

def idle (b c d f g h : Nat) : Strip :=
  lots [B] b ++ lots [C,A] c ++ lots [D] d ++ lots [F,A,A] f ++
  lots [G,A] g ++ lots [H,A,A] h

theorem resting (b c d f g h : Nat) : flow (idle b c d f g h) 0=some 0 := by
  have one := routes (s:=[B]) (i:=0) rfl b
  have two := routes (s:=[C,A]) (i:=0) rfl c
  have three := routes (s:=[D]) (i:=0) rfl d
  have four := routes (s:=[F,A,A]) (i:=0) rfl f
  have five := routes (s:=[G,A]) (i:=0) rfl g
  have six := routes (s:=[H,A,A]) (i:=0) rfl h
  simp [idle,flow_join,one,two,three,four,five,six]

def first_up (s : Strip) (e b c d f g h : Nat) : Strip :=
  s ++ (lots [E,A] e ++ [A] ++ idle b c d f g h)

theorem at_zero {s : Strip} (u : s=[C] ∨ s=[F,A] ∨ s=[H,A])
    (e b c d f g h : Nat) : solo (first_up s e b c d f g h)=1 := by
  have lift := routes (s:=[E,A]) (i:=1) rfl e
  apply close_loop (by decide) (up _ u)
  rw [flow_join,flow_join,lift]
  exact resting ..

def higher (b d e g : Nat) : Strip :=
  [E] ++ (lots [D] d ++ [A] ++ lots [E,A] e ++ lots [B] b ++ lots [G,A] g)

theorem at_one (b d e g : Nat) : solo (higher b d e g)=1 := by
  have h : onlyFrom [E] 1 2 := by
    apply cropped _ _ _ _ (by simp) (by decide)
    intro i a
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> rfl
  apply close_loop (by decide) h
  have first := routes (s:=[D]) (i:=2) rfl d
  have second : flow [A] 2=some 1 := rfl
  have third := routes (s:=[E,A]) (i:=1) rfl e
  have fourth := routes (s:=[B]) (i:=1) rfl b
  have last := routes (s:=[G,A]) (i:=1) rfl g
  simp only [flow_join,first,second,third,fourth,last,Option.bind_some]

end Xinghan.Marked.Cut
