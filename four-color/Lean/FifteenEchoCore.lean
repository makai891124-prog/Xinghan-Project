import FifteenEchoGate

/-!
宿主三臂按 8、4、0 接入。两种核心的过去只差一次整体对极转动。所有段上、下两侧的选择和真实边号都保持。
-/
namespace Xinghan.Marked.Contact.Span.Echo
open Q

open Edge
variable {n : Nat}

/-- Turn the core over between the two poles, preserving the cyclic order on the sphere.
    The transport is applied to both core halves, not to the segment films. -/
def pole (e : Core) : Core :=
  ([28,31,22,24,32,29,21,18,30,33,19,27,35,26,25,34,16,20,7,10,17,6,2,23,3,14,13,11,
    0,5,8,1,4,9,15,12] : List Core)[e.val]'e.isLt

theorem pole_twice (e : Core) : pole (pole e)=e := by
  revert e
  decide

def tilt (b : Bool) (e : Core) := if b then pole e else e
def here (b : Bool) (a : Core) : Pair := core (tilt b a)
def chart (b : Bool) (e f : Core) := j (here b e) (here b f)

/-- Entry in the cyclic order (8,4,0). -/
def returnTo (x : Bool) (h : Slot) : Core :=
  if output x h=1 then 8 else if output x h=α₁ then 4 else 0

def old (w : Word n) : Edge n → Core
  | central c => c
  | next i h => returnTo (w i) h

def measure (b : Bool) (w : Word n) (e f : Edge n) := chart b (old w e) (old w f)

theorem retained (b : Bool) (w : Word n) (e f : Core) :
    measure b w (central e) (central f)=chart b e f := rfl

theorem signal (b : Bool) (w : Word n) :
    measure b w (central 2) (central 22)=true := by
  rw [retained]; cases b <;> decide

theorem corner (b : Bool) : Corner (chart b) 4 8 0 := by
  constructor <;> cases b <;> decide

theorem types (b : Bool) :
    chart b 4 4=b ∧ chart b 8 8=b ∧ chart b 0 0=false := by
  cases b <;> decide

def tap (i : Fin n) := Edge.next i 4

theorem lift (w : Word n) (i : Fin n) :
    old w (tap i)=selectArm (4:Core) 8 (w i) := by
  simp only [tap,old]
  cases w i <;> rfl

theorem zero_read (w : Word n) (i k : Fin n) :
    measure false w (tap i) (tap k)=false := by
  rw [measure,lift,lift]
  exact silent_gate (corner _) (types _).1 (types _).2.1 _ _

theorem same_read (w : Word n) (i k : Fin n) :
    measure true w (tap i) (tap k) = !(w i ^^ w k) := by
  rw [measure,lift,lift]
  exact equality_gate (corner _) (types _).1 (types _).2.1 _ _

theorem one_read (w : Word n) (i : Fin n) :
    measure false w (central 19) (tap i)=w i ∧
    measure true w (central 8) (tap i)=w i := by
  simp only [measure,tap,old]
  cases w i <;> decide

def pin (n i : Nat) : Edge n :=
  if h : 0<i ∧ i≤n then tap ⟨i-1,by omega⟩ else central 4

theorem pinned (w : Word n) (i : Nat) :
    old w (pin n i)=selectArm (4:Core) 8 (wire w i) := by
  unfold pin wire
  split
  · apply lift
  rfl

theorem true_pair (w : Word n) (q : Link) :
    measure true w (pin n q.1) (pin n q.2) = !(ask w q) := by
  rw [measure,pinned,pinned]
  exact equality_gate (corner _) (types _).1 (types _).2.1 _ _

end Xinghan.Marked.Contact.Span.Echo
