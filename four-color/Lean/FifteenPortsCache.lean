import FifteenPortsLazy

/-!
把一列在所有实边上的取值存下来。遗漏的边名走原函数，所以缓存甚至在未出现的边名上也保持逐项相等。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}
variable {L R : List (Form E)} {h : Form E}
variable {W : List (E → P)} {r₁ r₂ : Form E}

structure Page (E : Type) where
  known : List (E × P)
  fallback : E → P

def store (s : List E) (x : E → P) : Page E := ⟨s.map (fun e => (e,x e)),x⟩

variable [DecidableEq E]

def fetchVal (x : E → P) (a : E) : List (E × P) → P
  | [] => x a
  | (b,i)::z => if a=b then i else fetchVal x a z

def fetchPage (p : Page E) (e : E) := fetchVal p.fallback e p.known

theorem fetchVal_ok (s : List E) (x : E → P) (a : E) :
    fetchVal x a (s.map (fun e => (e,x e)))=x a := by
  induction s with
  | nil => rfl
  | cons b s ih =>
    rw [List.map_cons,fetchVal,ih]
    split
    next t => rw [t]
    next => rfl

theorem get_ok (s : List E) (x : E → P) : fetchPage (store s x)=x := by
  funext a
  exact fetchVal_ok s x a

def cache (s : List E) (W : List (E → P)) := (W.map (store s)).map fetchPage

theorem cache_id (s : List E) (W : List (E → P)) : cache s W=W := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    rw [cache,List.map_cons,List.map_cons,get_ok]
    exact congrArg (w :: ·) ih

def startFast (s : List E) (W : List (E → P)) : List (Form E) → List (E → P)
  | [] => W
  | h::L => cache s (step h (startFast s W L))

def fastColumns (f : List (Star E)) :=
  startFast (names f) ((names f).map column) (f.map total)

theorem start_eq (s : List E) (W : List (E → P)) (L : List (Form E)) :
    startFast s W L=reduce W L := by
  induction L with
  | nil => rfl
  | cons h L ih => rw [startFast,cache_id,ih,reduce]

def fastElect (s : List E) : List (Star E) → List (E → P) → List (Star E)
  | [],_ => []
  | v::A,W =>
    match pivot (turn v) W with
    | none => fastElect s A W
    | some y => fastElect s A (cache s (W.map (squash (turn v) y))) ++ [v]

theorem elect_eq (s : List E) (A : List (Star E)) (W : List (E → P)) :
    fastElect s A W=elect A W := by
  induction A generalizing W with
  | nil => rfl
  | cons v A ih =>
    rw [fastElect,elect]
    cases pivot (turn v) W <;> simp only [ih,cache_id]

def selected (f : List (Star E)) := fastElect (names f) f (fastColumns f)

theorem selection_ok (f : List (Star E)) : selected f=listens f := by
  rw [selected,elect_eq,fastColumns,start_eq]; rfl

end Xinghan.Marked.Ports
