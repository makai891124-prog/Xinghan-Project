import FifteenPortsCache

/-!
读转向、按符号反向恢复、放点与查询的执行入口。每个加速版都与相应的证明定义在全部输入上相等。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}
variable {L R : List (Form E)} {h : Form E}
variable {W : List (E → P)} {r₁ r₂ : Form E}

variable [DecidableEq E]

def fastFit (s : List E) (r : Star E → P) :
    List (Star E) → List (E → P) → Page E → Page E
  | [],_,p => p
  | v::A,W,p =>
    match pivot (turn v) W with
    | none => fastFit s r A W p
    | some y =>
      fastFit s r A (cache s (W.map (squash (turn v) y)))
        (store s (tune (turn v) y (r v) (fetchPage p)))

theorem fit_eq (s : List E) (r : Star E → P) (A : List (Star E)) (W : List (E → P))
    (p : Page E) : fetchPage (fastFit s r A W p)=fit r A W (fetchPage p) := by
  induction A generalizing W p with
  | nil => rfl
  | cons v A ih =>
    rw [fastFit,fit]
    cases pivot (turn v) W <;> simp only [ih,cache_id,get_ok]

def play (f : List (Star E)) (b : Star E → Bool) :=
  fetchPage (fastFit (names f) (fun v => if b v then .a else .b)
    f (fastColumns f) (store (names f) bare))

theorem play_eq (f : List (Star E)) (b : Star E → Bool) : play f b=trial f b := by
  rw [play,fit_eq,get_ok,fastColumns,start_eq]; rfl

def run (f : List (Star E)) :=
  let l := pad (selected f)
  mark l (look f l bare) bare

theorem run_eq (f : List (Star E)) : run f=draw f := by
  simp only [run,selection_ok,look_match]
  rfl

theorem run_test (a : e∈edges f) (c : Joined f) :
    query f (run f)=1 ↔ ∃ b,survives f b := by
  rw [query_match,run_eq,dual_control a c]

theorem run_budget (p : Paired f) (c : Joined f) (a : e∈edges f) :
    (score f (run f)=1 ↔ ∃ x,Proper f x) ∧
    mass (names f) (run f)≤3*((f.length+5)/6) := by
  rw [run_eq]
  exact half_price p c a

end Xinghan.Marked.Ports
