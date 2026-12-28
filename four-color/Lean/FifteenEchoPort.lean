import FifteenEchoCore

/-!
穷尽读数的形状只需看两类位置。施加标定后，每个物理两点读数恰是一位常数、带符号的单坐标或带符号的双坐标异或。
-/
namespace Xinghan.Marked.Contact.Span.Echo
open Q

open Edge
variable {n : Nat}

inductive Tag (n : Nat) where
  | fixed (e : Core)
  | swap (i : Fin n) (negated : Bool)

def site : Edge n → Tag n
  | central a => .fixed a
  | next i h => if active h then .swap i (returnTo false h == 8)
      else .fixed (returnTo false h)

def ref (w : Word n) : Tag n → Core
  | .fixed a => a
  | .swap i b => selectArm (4:Core) 8 (w i ^^ b)

theorem matches_site (w : Word n) (e : Edge n) : old w e=ref w (site e) := by
  cases e with
  | central a => rfl
  | next i h =>
    have z (x : Bool) (k : Slot) :
        returnTo x k = if active k then selectArm (4:Core) 8 (x ^^ (returnTo false k == 8))
          else returnTo false k := by
      revert x k
      decide
    simp only [old,site]
    rw [z (w i)]
    split <;> rfl

/-- In the unturned case every question can be reduced to a constant or
    one signed coordinate. In the turned case allow arbitrary two-wire parity. -/
def reducible (b : Bool) (u : Word n → Bool) :=
  ∃ (q : Link) (s : Bool), (b=false → q.1=0) ∧ ∀ w, u w=(ask w q ^^ s)

theorem constant_read (b v : Bool) : reducible (n:=n) b (fun _ => v) :=
  ⟨(0,0),v,fun _ => rfl,fun _ => by simp [ask,wire_zero]⟩

theorem unary (b : Bool) (i : Fin n) (f : Bool → Bool) :
    reducible b (fun w => f (w i)) := by
  by_cases h : f false=f true
  · have t : (fun w : Word n => f (w i)) = (fun _ => f false) := by
      funext w; cases w i <;> simp [h]
    rw [t]
    exact constant_read _ _
  refine ⟨(0,i.val+1),f false,fun _ => rfl,fun w => ?_⟩
  change f (w i) = (ask w (0,i.val+1) ^^ f false)
  rw [local_read]
  cases w i
  · simp
  generalize f false=x at *
  generalize f true=y at *
  cases x <;> cases y <;> first | rfl | contradiction

theorem reduction_all (b : Bool) (e f : Edge n) :
    reducible b (fun w => measure b w e f) := by
  simp only [measure,matches_site]
  cases site e with
  | fixed a =>
    cases site f with
    | fixed c => exact constant_read b (chart b a c)
    | swap i u => exact unary b i (fun d => chart b a (selectArm 4 8 (d ^^ u)))
  | swap i u =>
    cases site f with
    | fixed a => exact unary b i (fun d => chart b (selectArm 4 8 (d ^^ u)) a)
    | swap k v =>
      cases b
      · have g : ∀ x y, chart false (selectArm 4 8 x) (selectArm 4 8 y)=false :=
          silent_gate (corner _) (types _).1 (types _).2.1
        simp only [ref,g]
        exact constant_read _ _
      have g : ∀ x y, chart true (selectArm 4 8 x) (selectArm 4 8 y) = !(x ^^ y) :=
        equality_gate (corner _) (types _).1 (types _).2.1
      refine ⟨(i.val+1,k.val+1),!(u ^^ v),by simp,fun w => ?_⟩
      simp only [ref,g,ask,wire_letter]
      cases w i <;> cases w k <;> cases u <;> cases v <;> rfl

end Xinghan.Marked.Contact.Span.Echo
