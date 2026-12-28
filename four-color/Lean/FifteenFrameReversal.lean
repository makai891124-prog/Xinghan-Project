import FifteenFrameDecoding

/-!
一段的球面网有两种朝向。镜像重新命名每条边，读数仍描述同一物理表，但词的每一位取反。半周转动则稳定裸核心的整张表。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Compass
open Q Edge
variable {n : Nat}

/-- Global reflection exchanges pairs of the eight charts. -/
def partner (f : Face) : Face :=
  ([4,5,6,7,0,1,2,3] : List Face)[f.val]'f.isLt
def revSlot (k : Slot) : Slot :=
  ([2,3,0,1,7,10,11,4,8,9,5,6] : List Slot)[k.val]'k.isLt

def oneMirror : Edge 1 → Edge 1
  | central k => central (mirror k)
  | next i h => next i (revSlot h)

theorem slot_return (w : Word 1) (e : Edge 1) :
    old w (oneMirror e)=mirror (old (fun j => !(w j)) e) := by
  have h : ∀ b k, returnTo b (revSlot k)=mirror (returnTo (!b) k) := by decide
  cases e with
  | central => rfl
  | next i t => exact h _ _

theorem turn_partner (f : Face) (k : Core) :
    move f (mirror k)=move (partner f) k := by
  revert f k;decide

theorem reflected (f : Face) (w : Word 1) (a b : Edge 1) :
    read (f,w) (oneMirror a,oneMirror b)=
    read (partner f,fun j => !(w j)) (a,b) := by
  simp only [read,grid,slot_return,turn_partner]

theorem reflected_word_changes (w : Word 1) : w≠fun j => !(w j) := by
  intro h
  have p : w 0= !(w 0) := congrFun h 0
  simp at p

set_option maxHeartbeats 2000000 in
theorem half_turn (i j₀ : Core) :
    j (core (quarter (quarter i))) (core (quarter (quarter j₀)))=j (core i) (core j₀) := by
  revert i j₀;decide

def back (f : Face) (e : Core) :=
  let u := if f.val%2=1 then quarter (quarter (quarter e)) else e
  let v := if parity f then pole u else u
  if f.val≥4 then mirror v else v

theorem invert (f : Face) (e : Core) : move f (back f e)=e ∧ back f (move f e)=e := by
  revert f e;decide

end Xinghan.Marked.Contact.Span.Echo.Compass
