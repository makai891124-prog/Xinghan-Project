import FifteenPathFace

/-!
同面允许的所有读数都能转成一组内的带符号异或。旧核心的固定提问允许使用已知常数。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

open Compass

def choice (u : Word n → Bool) :=
  ∃ (k : Nat) (l : Link) (t : Bool),
    confined (zig n) k l ∧ ∀ w, u w=(ask w l ^^ t)

theorem same_one (v : Bool) : choice (n:=n) (fun _ => v) := by
  exact ⟨0,(0,0),v,by intro w;simp [ask,wire_zero],by intro w;simp [ask,wire_zero]⟩

theorem letter_only (i : Fin n) (g : Bool → Bool) :
    choice (fun w => g (w i)) := by
  by_cases p : g false=g true
  · have d : (fun w : Word n => g (w i)) = (fun _ => g false) := by
      funext w;cases w i <;> simp [p]
    rw [d];exact same_one _
  refine ⟨zig n i,(0,i.val+1),g false,?_,?_⟩
  · intro w;simp [ask,wire_zero,wire_letter,keep]
  intro w
  change g (w i)=(ask w (0,i.val+1) ^^ g false)
  rw [local_read]
  cases w i
  · simp
  generalize g false=a at *
  generalize g true=b at *
  cases a <;> cases b <;> first | rfl | contradiction

theorem gate_only (f : Face) (i j : Fin n) (x y : Bool) (r : zig n i=zig n j) :
    choice (n:=n) (fun w => Compass.grid f (Compass.arm (w i ^^ x)) (Compass.arm (w j ^^ y))) := by
  simp only [Compass.gate]
  cases Compass.parity f
  · simp only [Bool.false_and];exact same_one _
  refine ⟨zig n j,(i.val+1,j.val+1),!(x ^^ y),?_,?_⟩
  · intro w;simp [ask,wire_letter,keep,r]
  intro w
  simp only [ask,wire_letter]
  cases w i <;> cases w j <;> cases x <;> cases y <;> rfl

theorem signed (f : Face) {q : Query n} (r : within q) :
    choice (fun w => Compass.read (f,w) q) := by
  unfold within at r
  simp only [Compass.read,matches_site]
  generalize site q.1=a at *
  generalize site q.2=b at *
  cases a <;> cases b
  · rename_i a b
    exact same_one (Compass.grid f a b)
  · rename_i a i y
    exact letter_only i (fun u => Compass.grid f a (Compass.arm (u ^^ y)))
  · rename_i i y a
    exact letter_only i (fun u => Compass.grid f (Compass.arm (u ^^ y)) a)
  rename_i i x j y
  exact gate_only f i j x y r

end Xinghan.Marked.Contact.Span.Echo.Local
