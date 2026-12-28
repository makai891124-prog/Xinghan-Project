import FifteenEchoTrigger

/-!
保留原来的三臂接法，核心两面一起移动。八张表共有一个始终可用的非零标记。三个固定问题认出方向，随后可以用每段一问读出所有选择。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Compass
open Q Edge
variable {n : Nat}

abbrev Face := Fin 8
abbrev State (n : Nat) := Face × Word n

def quarter (e : Core) : Core :=
  ([5,0,7,6,8,9,10,11,12,1,13,14,15,3,2,4,20,16,22,21,23,24,25,17,26,27,19,18,
    31,28,32,33,34,29,35,30] : List Core)[e.val]'e.isLt

def mirror (e : Core) : Core :=
  ([0,5,6,7,8,1,2,3,4,9,14,13,15,11,10,12,17,16,19,18,23,27,26,20,25,24,22,21,
    33,29,35,31,34,28,32,30] : List Core)[e.val]'e.isLt

def parity (f : Face) := decide (f.val/2%2=1)

/-- Pullback of the *old* physical address. -/
def move (f : Face) (e : Core) :=
  let u := if f.val≥4 then mirror e else e
  let v := if parity f then pole u else u
  if f.val%2=1 then quarter v else v

def grid (f : Face) (a b : Core) := j (core (move f a)) (core (move f b))
def read (s : State n) (q : Query n) :=
  grid s.1 (old s.2 q.1) (old s.2 q.2)

theorem symmetric (f : Face) (a b : Core) : grid f a b=grid f b a := by
  exact Span.symmetric _ _

def fixed (n : Nat) (a b : Core) : Query n := (central a,central b)
theorem first (s : State n) : read s (fixed n 2 22)=true := by
  have h : ∀ f, grid f 2 22=true := by decide
  exact h _

def code3 (f : Face) := (grid f 0 1,grid f 0 28,grid f 2 19)
theorem separate (f g : Face) (h : code3 f=code3 g) : f=g := by
  revert h f g
  decide

def arm (x : Bool) := selectArm (4:Core) 8 x
def signs (f : Face) (a : Core) (x : Bool) := grid f a (arm x)

theorem gate (f : Face) (x y : Bool) :
    grid f (arm x) (arm y)=(parity f && !(x ^^ y)) := by
  revert f x y
  decide

def column (n : Nat) (a : Core) (i : Fin n) (v : Bool) : Query n :=
  (central a, next i (if v then 8 else 4))

theorem reflect (w : Word n) (i : Fin n) (v : Bool) :
    old w (next i (if v then 8 else 4))=arm (w i ^^ v) := by
  simp only [old]
  cases w i <;> cases v <;> rfl

theorem entry (f : Face) (w : Word n) (a : Core) (i : Fin n) (v : Bool) :
    read (f,w) (column n a i v)=signs f a (w i ^^ v) := by
  simp only [read,column,old,signs]
  cases w i <;> cases v <;> rfl

def anchor (f : Face) : Core :=
  ([19,28,8,8,29,18,8,8] : List Core)[f.val]'f.isLt

theorem lookup (f : Face) (w : Word n) (i : Fin n) :
    read (f,w) (column n (anchor f) i false)=w i := by
  have g : ∀ f x, signs f (anchor f) x=x := by decide
  rw [entry,g,Bool.xor_false]

theorem identifies (s t : State n) (same : ∀ q, read s q=read t q) : s=t := by
  rcases s with ⟨f,w⟩
  rcases t with ⟨g,v⟩
  have d : code3 f=code3 g := Prod.ext (same (fixed n 0 1))
    (Prod.ext (same (fixed n 0 28)) (same (fixed n 2 19)))
  have e := separate _ _ d
  subst g
  have a : w=v := by
    funext i
    rw [← lookup f w i,← lookup f v i,same]
  rw [a]

end Xinghan.Marked.Contact.Span.Echo.Compass
