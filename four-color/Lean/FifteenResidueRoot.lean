import FifteenPhase

/-!
特征二的任意域。四个值 0、x、y、x+y 的幂和等于三次项乘共同因子。这里的 x 和 y 可以是有理函数域中的不定元。
-/
namespace Xinghan.Marked.Residue
open Lean.Grind
variable {n : Nat} {K : Type} [Field K] [IsCharP K 2]

def quad (x y : K) := x*x + x*y + y*y
def delta (x y : K) := x*y*(x+y)
def orbit (x y : K) (f : K → K) := f 0 + f x + f y + f (x+y)

theorem center (x y s : K) :
    let a := s+x
    let b := s+y
    let c := s+(x+y)
    (a+b+c=s) ∧ (a*b+b*c+c*a+s^2=quad x y) ∧
    (a*b*c + s*(a*b+b*c+c*a)=delta x y) ∧ ((a+b)*(b+c)*(c+a)=delta x y) := by
  unfold quad delta;grind

theorem roots (x y : K) :
    ∀ t ∈ [0,x,y,x+y], t^4=quad x y*t^2+delta x y*t := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,quad,delta]
  rintro t (rfl|rfl|rfl|rfl) <;> grind

theorem linear (x y a b : K) (g h : K → K) :
    orbit x y (fun t => a*g t + b*h t) = a*orbit x y g+b*orbit x y h := by
  unfold orbit;grind

theorem frobenius (x y : K) (g : K → K) :
    orbit x y (fun t => g t ^ 2)=(orbit x y g)^2 := by
  unfold orbit;grind

/-- Coefficient of T^3 after reduction by T^4 + d T^2 + p T. -/
def cubic (d p : K) : Nat → K
  | 0 | 1 | 2 => 0
  | 3 => 1
  | m+4 => d*cubic d p (m+2) + p*cubic d p (m+1)

theorem reduce_root {t d p : K} (e : t^4=d*t^2+p*t) (n : Nat) :
    t^(n+4)=d*t^(n+2)+p*t^(n+1) := by
  rw [Semiring.pow_add,e,Semiring.pow_add,Semiring.pow_succ]
  grind

theorem power_sum (x y : K) (n : Nat) :
    orbit x y (fun t => t^n)=delta x y*cubic (quad x y) (delta x y) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 | 3 => simp only [orbit,cubic,delta];grind
    | m+4 =>
      let d := quad x y
      let p := delta x y
      have next : orbit x y (fun t => t^(m+4)) =
          orbit x y (fun t => d*t^(m+2)+p*t^(m+1)) := by
        simp only [orbit]
        rw [reduce_root (roots x y 0 (by simp)),reduce_root (roots x y x (by simp)),
          reduce_root (roots x y y (by simp)),reduce_root (roots x y (x+y) (by simp))]
      rw [next,linear x y d p (fun t => t^(m+2)) (fun t => t^(m+1)),
        ih (m+2) (by omega),ih (m+1) (by omega),cubic]
      unfold d p;grind

end Xinghan.Marked.Residue
