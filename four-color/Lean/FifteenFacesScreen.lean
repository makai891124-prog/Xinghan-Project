import FifteenTradePay

/-!
在立方体上给六个面各写一位。三个方向各是一对相对面。第 2 组的旧表须同时满足三条对面差与三条参考边读数。
-/
namespace Xinghan.Marked.Listen.Hear.Faces

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P} {z : Bool}
variable {p q : Probe} {g : Event} {s : Physical} {n : Nat}

abbrev Face := P × Bool
abbrev Paint := Face → Bool

def axis (x : State) : P → P
  | .z => x.first
  | .b => x.second
  | .a => x.third

def assemble (u : P → P) (t : P) : State := ⟨.b,t,u .z,u .b,u .a⟩
def mark (f : P → Bool) := f .z ^^ (f .b ^^ f .a)
def whole (x : State) (t : P) := side t x.core ^^ mark (fun i => side t (axis x i))
def mixed (F : Paint) (i : P) := F (i,false) ^^ F (i,true)

def turn : P → P | .z => .b | .b => .a | .a => .z
def across (F : Paint) (i : P) := F (turn i,false) ^^ F (turn (turn i),false)

def Shows (F : Paint) (x : State) := x.total=.b ∧
  (∀ i,side i (axis x i)=mixed F i) ∧ (∀ i,whole x i=across F i)

theorem axes (u : P → P) (t i : P) : axis (assemble u t) i=u i := by
  cases i <;> rfl

theorem orbit (i : P) : Fee.Flip i (turn i) (turn (turn i)) := by
  cases i <;> unfold Fee.Flip <;> decide

theorem ordered (h : Fee.Flip i j k) : j=turn i ∧ k=turn (turn i) ∨
    k=turn i ∧ j=turn (turn i) := by
  revert h
  cases i <;> cases j <;> cases k <;> unfold Fee.Flip <;> decide

theorem row_order (h : Fee.Flip i j k) (f : P → Bool) :
    mark f=(f i ^^ (f j ^^ f k)) := by
  rcases ordered h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    cases i <;> simp only [mark,turn,Bool.xor_comm,Bool.xor_left_comm]

theorem base_order (F : Paint) (h : Fee.Flip i j k) :
    across F i=(F (j,false) ^^ F (k,false)) := by
  rcases ordered h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact Bool.xor_comm _ _

theorem forward (h : Fee.Flip i j k) : Fee.Flip j k i :=
  ⟨h.2.2,h.1.symm,h.2.1.symm⟩

theorem swap (h : Fee.Flip i j k) : Fee.Flip j i k :=
  ⟨h.1.symm,h.2.2,h.2.1⟩

theorem tally (h : Fee.Flip i j k) (x : State) (t : P) :
    whole x t=(side t x.core ^^ (side t (axis x i) ^^
      (side t (axis x j) ^^ side t (axis x k)))) := by
  unfold whole
  rw [row_order h]

theorem two_sides (h : Fee.Flip i j k) (t : P) : (side i t ^^ side j t)=side k t := by
  have eq (u v : P) : side u v=side v u := by cases u <;> cases v <;> decide
  rw [eq i t,eq j t,eq k t]
  exact Fee.toggle (forward (forward h)) _

end Xinghan.Marked.Listen.Hear.Faces
