import FifteenWindowWeave

/-!
交界处交替放便宜的一轮和贵六问的一轮，尽可能让两个窗口共用昂贵的那一轮。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Window

open Faces
variable {a b c e : Route} {L M N R P S T U : Schedule} {X Y Z : Crowd}
variable {n m k i j d r : Nat}

theorem joined (a b : Route) (M : Schedule) :
    excess (block a b M)=excess [a]+excess M+excess [b] := by
  rw [block,apart,← apart [a] M];rfl

theorem push (a b : Route) (M : Schedule) (n : Nat) :
    excess (weave a b M (n+1))=excess [a]+excess M+excess (weave b a M n) := by
  rw [weave,apart,← apart [a] M];rfl

theorem cheap_all (k : ∀ e∈L,price e=143) : excess L=0 := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    have v := ih (fun _ a => k _ (List.mem_cons_of_mem _ a))
    have w := k _ List.mem_cons_self
    unfold excess at *
    rw [new_bill,List.length_cons]
    omega

theorem light (h : ∀ e∈block a b M,price e=143) (n : Nat) :
    excess (weave a b M n)=0 :=
  cheap_all (fun e k => h e (walls _ _ _ _ k))

theorem front (h : ∀ e∈a::M,price e=143) (v : price b=149) (n : Nat) :
    excess (weave a b M n)=toll n ∧ excess (weave b a M n)=toll (n+1) := by
  have x : excess [a]=0 := cheap_all (by simpa using h a List.mem_cons_self)
  have y : excess M=0 := cheap_all (fun _ i => h _ (List.mem_cons_of_mem _ i))
  have z : excess [b]=6 := by simp [excess,bill,v]
  induction n with
  | zero => simp [weave,joined,x,y,z,toll]
  | succ n ih =>
    rw [push,push,x,y,z,ih.1,ih.2]
    unfold toll
    omega

end Xinghan.Marked.Listen.Hear.Census.Window
