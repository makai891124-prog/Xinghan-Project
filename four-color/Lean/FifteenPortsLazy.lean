import FifteenPortsControl

/-!
只在查到那条边时才做加法，避免按需执行时查询其他边也重算前面的增量。仍然逐分支检查，不改变选择次序。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}
variable {L R : List (Form E)} {h : Form E}
variable {W : List (E → P)} {r₁ r₂ : Form E}

variable [DecidableEq E]

def tap (a : E) (i : P) (x : E → P) (b : E) := if a=b then x b + i else x b

theorem tap_eq (a : E) (i : P) (x : E → P) : tap a i x=bump a i x := by
  funext b
  by_cases q : b=a
  · subst b; simp [tap,bump_at]
  · rw [bump_off q]
    simp [tap,Ne.symm q]

def stripe (v : Star E) (k : P) (x : E → P) :=
  tap v.2.2 k (tap v.2.1 k (tap v.1 k x))

def steer (v : Star E) (k : P) (x : E → P) :=
  tap v.2.1 (-k) (tap v.1 k x)

def flatRead (s : List E) : List (Star E) → (E → P) → Q
  | [],x => delta s x
  | v::A,x => flatRead s A x + flatRead s A (stripe v .a x) + flatRead s A (stripe v .b x)

def roll (s : List E) (f : List (Star E)) : List (Star E) → (E → P) → Q
  | [],x => flatRead s f x
  | v::A,x => roll s f A (steer v .a x) + roll s f A (steer v .b x)

def query (f : List (Star E)) (x : E → P) := roll (names f) f f x

theorem flat_match (s : List E) (f : List (Star E)) (x : E → P) :
    flatRead s f x=flat s f x := by
  induction f generalizing x with
  | nil => rfl
  | cons v A ih =>
    simp only [flatRead,ih,stripe,tap_eq]
    rfl

theorem roll_match (s : List E) (f A : List (Star E)) (x : E → P) :
    roll s f A x=filterRows A (flat s f) x := by
  induction A generalizing x with
  | nil => exact flat_match s f x
  | cons v A ih =>
    simp only [roll,ih,steer,tap_eq]
    rfl

theorem query_match (f : List (Star E)) (x : E → P) : query f x=check f x :=
  roll_match (names f) f f x

def look (f : List (Star E)) : List (Pair E) → (E → P) → List Bool
  | [],_ => []
  | g::l,d =>
    let b := tap g.left g.power d
    let t := look f l b
    if query f (mark l t b)≠0 then false::t
    else true::look f l (tap g.right g.power d)

theorem look_match (f : List (Star E)) (l : List (Pair E)) (d : E → P) :
    look f l d=search f l d := by
  induction l generalizing d with
  | nil => rfl
  | cons g l ih =>
    simp only [look,search,query_match,tap_eq,ih]

def quick (f : List (Star E)) := mark (plan f) (look f (plan f) bare) bare

theorem quick_match (f : List (Star E)) : quick f=draw f := by
  rw [quick,look_match]; rfl

end Xinghan.Marked.Ports
