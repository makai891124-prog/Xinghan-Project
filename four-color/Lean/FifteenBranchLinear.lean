import FifteenBranchSchedule

/-!
一次门检查是逐项相乘，一次封边是三项加权和。任意长度、任意标记的未来都给出线性读数。
-/
namespace Xinghan.Marked.Branch

open Q

variable {E : Type} [DecidableEq E] {p q : List (Op E)} {x : E} {v : Star E}
  {d b : E → P} {f : Row E → Q} {ρ : Row E}

def applyOp : Op E → (E → P) → Row E → Row E
  | .gate v, _, r => fun c => test [v] c * r c
  | .close x, a, r => fun c =>
      step (a x) (r (put x .z c)) (r (put x .a c)) (r (put x .b c))

theorem pull (h : Linear f) (a : Op E) (d : E → P) :
    Linear (fun r => f (applyOp a d r)) := by
  constructor
  · intro u w
    have eq : applyOp a d (fun c => u c + w c) =
        fun c => applyOp a d u c + applyOp a d w c := by
      funext c
      cases a <;> simp only [applyOp,splash,step_add]
    rw [eq,h.plus]
  intro k u
  have eq : applyOp a d (fun c => k * u c) = fun c => k * applyOp a d u c := by
    funext c
    cases a with
    | gate v =>
      simp only [applyOp]
      rw [← massoc,prodQ _ k,massoc]
    | close x => exact step_scale _ _ _ _ _
  rw [eq,h.scale]

def run : List (Op E) → (E → P) → Row E → Row E
  | [], _, r => r
  | a :: p, d, r => run p d (applyOp a d r)

def start : Row E := fun _ => 1

def current (p : List (Op E)) (d : E → P) : Row E := run p d start

omit [DecidableEq E] in
theorem get_linear (c : E → P) : Linear (fun r : Row E => r c) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem future (p : List (Op E)) (d : E → P) (c : E → P) :
    Linear (fun r => run p d r c) := by
  induction p with
  | nil => exact get_linear c
  | cons a p ih => exact pull ih a d

theorem chain (p q : List (Op E)) (d : E → P) (r : Row E) :
    run (p++q) d r = run q d (run p d r) := by
  induction p generalizing r with
  | nil => rfl
  | cons a p ih => exact ih _

theorem run_agree (h : ∀ x ∈ closed p, d x = b x) (r : Row E) :
    run p d r = run p b r := by
  induction p generalizing r with
  | nil => rfl
  | cons a p ih =>
    cases a with
    | gate v => exact ih h _
    | close x =>
      have hx : d x = b x := h x List.mem_cons_self
      have up := ih (fun y m => h y (List.mem_cons_of_mem _ m))
      simp only [run,applyOp,hx,up]

end Xinghan.Marked.Branch
