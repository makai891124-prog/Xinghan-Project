import FifteenWindowCharge

/-!
同一个能还原的轮表，交替交换首尾。前一段的末轮也是下一段的首轮。所有轮次中都用相同的边号和相同的停止规则。
-/
namespace Xinghan.Marked.Listen.Hear.Census.Window

open Faces
variable {a b c e : Route} {L M N R P S T U : Schedule} {X Y Z : Crowd}
variable {n m k i j d r : Nat}

def block (a b : Route) (M : Schedule) := (a::M)++[b]

def weave (a b : Route) (M : Schedule) : Nat → Schedule
  | 0 => block a b M
  | n+1 => (a::M)++weave b a M n

theorem side (a b : Route) (M : Schedule) (n : Nat) :
    ∃ S,weave a b M n=a::S := by
  cases n with
  | zero => exact ⟨_,rfl⟩
  | succ n => exact ⟨_,rfl⟩

theorem around : e∈block b a M ↔ e∈block a b M := by
  simp only [block,List.mem_append,List.mem_cons]
  grind

theorem walls (a b : Route) (M : Schedule) (n : Nat) :
    e∈weave a b M n → e∈block a b M := by
  induction n generalizing a b with
  | zero => exact id
  | succ n ih =>
    rw [weave]
    intro t
    rcases List.mem_append.mp t with m|m
    · exact List.mem_append_left _ m
    exact around.mp (ih _ _ m)

theorem solid (h : Reads d (block a b M)) (n : Nat) :
    Solid d (n+1) (weave a b M n) := by
  intro X
  induction n generalizing a b with
  | zero => exact one (lock (by simp [weave,block]) (h X))
  | succ n ih =>
    have y : Reads d (block b a M) :=
      fun Y Z g => h Y Z (weaken g (fun _ p => around.mpr p))
    have r := ih y
    obtain ⟨S,f⟩ := side b a M n
    rw [weave,f]
    rw [f] at r
    exact next_cut (lock (by simp) (h X)) r

theorem true_routes (h : Real (block a b M)) (n : Nat) : Real (weave a b M n) :=
  fun e u => h e (walls _ _ _ _ u)

theorem rounds (a b : Route) (M : Schedule) (n : Nat) :
    (weave a b M n).length=span (M.length+1) n := by
  induction n generalizing a b with
  | zero => simp [weave,block,span]
  | succ n ih =>
    rw [weave,List.length_append,List.length_cons,ih]
    simp only [span,Nat.mul_succ]
    omega

end Xinghan.Marked.Listen.Hear.Census.Window
