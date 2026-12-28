import FifteenSpanLocal

/-!
在核心的两个自由变量上计算原始两点读数。输入是四列的二元掩码与两组操作因子，没有输入合法着色。四元素求和只留下两项。
-/
namespace Xinghan.Marked.Contact.Span
open Q

abbrev Core := Fin 36
abbrev Slot := Fin 12
abbrev Form := Q → Q → Q
abbrev Pair := Q × Q
abbrev α₁ : Q := exp .a
abbrev α₂ : Q := exp .b

/-- Components 0,1 are the pinned labels, 2,3 the unfixed axes.
    Integers are masks of binary linear combinations of these four inputs. -/
def linear (m : Nat) (s t : Q) : Q :=
  (if m%2=1 then (1:Q) else 0) +
  (if m/2%2=1 then α₁ else 0) +
  (if m/4%2=1 then s else 0) +
  (if m/8%2=1 then t else 0)

def coeff (e : Core) : Nat :=
  [2,2,1,3,1,1,3,2,3,1,3,2,2,3,1,3,1,2,8,6,1,9,8,2,9,4,6,4,1,14,8,13,9,2,4,6][e.val]'e.isLt

def root (e : Core) : Form := linear (coeff e)

def factors : List Nat := [1,2,6,9,3,4,13,8,3,14]
def product (s t : Q) : List Nat → Q
  | [] => 1
  | h::r => linear h s t * product s t r

def weight (x y : Q) :=
  let z := product x y (factors++factors)
  z*z

def each (f : Q → Q) := f 0+f 1+f α₁+f α₂
def collect (f : Form) := each fun s => each fun t => weight s t * f s t

theorem two_terms (s t : Q) : weight s t =
    if s=1 ∧ t=α₁ ∨ s=α₂ ∧ t=α₂ then α₂ else 0 := by
  rcases s with _|(_|_|_) <;> rcases t with _|(_|_|_) <;> decide

theorem reduction (f : Form) :
    collect f = α₂ * f 1 α₁ + α₂ * f α₂ α₂ := by
  simp only [collect,each,two_terms]
  simp (config := { decide := true })

def code (f : Form) : Pair := (f 1 α₁, f α₂ α₂)
def constant (x : Q) : Pair := (x,x)
def j (x y : Pair) : Bool :=
  decide (echo (α₂*(x.1*y.1) + α₂*(x.2*y.2))=1)

theorem pair_read (f g : Form) : j (code f) (code g) = true ↔
    echo (collect (fun s t => f s t * g s t)) = 1 := by
  rw [reduction]
  unfold j
  rw [decide_eq_true_eq]
  rfl

theorem symmetric (x y : Pair) : j x y = j y x := by
  unfold j
  rw [prodQ x.1 y.1,prodQ x.2 y.2]

theorem constant_pair (x y : Q) : j (constant x) (constant y) = false := by
  simp [j,constant,echo,Ne.symm one_nz]

def core (e : Core) : Pair := code (root e)
theorem three_arms : core 4=constant 1 ∧ core 0=constant α₁ ∧ core 8=constant α₂ := by decide
theorem common : j (core 18) (core 18)=true := by decide
theorem switches : j (core 18) (constant α₁)=false ∧ j (core 18) (constant 1)=true := by decide

end Xinghan.Marked.Contact.Span
