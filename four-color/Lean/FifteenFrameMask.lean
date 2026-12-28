import FifteenFrameMove

/-!
只需四个无比较方向和一个比较方向就能给任意长度的问卷计价。先将四个无比较方向的位值换成共同零点。每个活动问题最多影响三个独立方向里的两个。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Compass
open Q Edge
variable {n : Nat}

/-- The four quiet frames in the order 0,1,4,5. Last two are reflections. -/
abbrev Quiet := Fin 4
def image (a : Quiet) : Face := if a=0 then 0 else if a=1 then 1 else if a=2 then 4 else 5
def offset (a : Quiet) := decide (a=0 ∨ a=3)
def state (a : Quiet) (w : Word n) : State n := (image a,fun i => w i ^^ offset a)

theorem image_inj : Function.Injective image := by
  intro i j
  revert i j
  decide

theorem state_inj (a : Quiet) (w v : Word n) (h : state a w=state a v) : w=v := by
  have k := congrArg Prod.snd h
  funext i
  simpa [state] using congrFun k i

structure Mask where
  test : Quiet → Bool
  base : Bool
  rev : Bool
  size : (test 0).toNat+(test 1).toNat+(test 2).toNat ≤ 2
  same : test 1=test 3

def Mask.value (a : Quiet) (z : Bool) (m : Mask) :=
  m.base ^^ (m.test a && (z ^^ m.rev))

def neutral (k : Core) := signs 0 k true
def sense (k : Core) (a : Quiet) := signs (image a) k false ^^ signs (image a) k true

theorem small (k : Core) (h : 18≤k.val) :
    (sense k 0).toNat+(sense k 1).toNat+(sense k 2).toNat ≤ 2 ∧
    sense k 1=sense k 3 ∧ signs 6 k false=signs 6 k true := by
  revert h k
  decide

theorem turn (k : Core) (h : 18≤k.val) (a : Quiet) (x : Bool) :
    signs (image a) k (x ^^ offset a)=(neutral k ^^ (sense k a && x)) := by
  revert h k a x
  decide

def mask (k : Core) (h : 18≤k.val) (v : Bool) : Mask :=
  ⟨sense k,neutral k,v,(small _ h).1,(small _ h).2.1⟩

theorem upper (k : Core) (h : 18≤k.val) (a : Quiet) (x v : Bool) :
    signs (image a) k (x ^^ offset a ^^ v)=Mask.value a x (mask k h v) := by
  have t : (x ^^ offset a ^^ v)=(x ^^ v ^^ offset a) := by
    cases x <;> cases v <;> cases offset a <;> rfl
  rw [t,turn k h];rfl

theorem mute (k : Core) (h : 18≤k.val) (x y : Bool) :
    signs 6 k x=signs 6 k y := by
  cases x <;> cases y <;> simp [(small k h).2.2]

theorem lower (k : Core) (h : k.val<18) (a : Quiet) (x : Bool) :
    signs (image a) k x=false := by
  revert h k a x
  decide

theorem quiet_off (a : Quiet) : parity (image a)=false := by revert a;decide

end Xinghan.Marked.Contact.Span.Echo.Compass
