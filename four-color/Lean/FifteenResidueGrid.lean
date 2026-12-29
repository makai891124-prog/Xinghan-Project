import FifteenResidueRoot

/-!
独立自由坐标有多少个，幂和就给出多少份 p。下标使用有限类型，零维的空乘积也包括在内。
-/
namespace Xinghan.Marked.Residue
open Lean.Grind
variable {n : Nat} {K : Type} [Field K] [IsCharP K 2]

def front {V : Type} (t : V) (u : Fin n → V) : Fin (n+1) → V :=
  fun i => Fin.cases t u i

def grid (x y : K) : (n : Nat) → ((Fin n → K) → K) → K
  | 0,f => f (fun i => Fin.elim0 i)
  | n+1,f => orbit x y fun t => grid x y n fun u => f (front t u)

def separated : (n : Nat) → (Fin n → K) → K
  | 0,_ => 1
  | n+1,w => w 0 * separated n fun i => w i.succ

def monomial (e : Fin n → Nat) (u : Fin n → K) := separated n (fun i => u i ^ e i)
def coefficient (d p : K) (e : Fin n → Nat) := separated n (fun i => cubic d p (e i))

theorem grid_linear (x y a b : K) (f g : (Fin n → K) → K) :
    grid x y n (fun u => a*f u+b*g u) = a*grid x y n f+b*grid x y n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [grid]
    have h (t) := ih (fun u => f (front t u)) (fun u => g (front t u))
    simp only [h];exact linear _ _ _ _ _ _

theorem grid_sum (x y : K) (f g : (Fin n → K) → K) :
    grid x y n (fun u => f u+g u) = grid x y n f+grid x y n g := by
  simpa only [Semiring.one_mul] using grid_linear x y 1 1 f g

theorem grid_scale (x y a : K) (f : (Fin n → K) → K) :
    grid x y n (fun u => a*f u) = a*grid x y n f := by
  simpa only [Semiring.zero_mul,Semiring.add_zero] using grid_linear x y a 0 f f

theorem grid_square (x y : K) (f : (Fin n → K) → K) :
    grid x y n (fun u => f u^2)=(grid x y n f)^2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [grid]
    have h (t) := ih (fun u => f (front t u))
    simp only [h];exact frobenius _ _ _

def onGrid (x y : K) (u : Fin n → K) := ∀ i, u i ∈ [0,x,y,x+y]

omit [IsCharP K 2] in
theorem grid_congr (x y : K) (f g : (Fin n → K) → K)
    (p : ∀ u, onGrid x y u → f u=g u) :
    grid x y n f=grid x y n g := by
  induction n with
  | zero => exact p _ (fun i => Fin.elim0 i)
  | succ n ih =>
    have h (t : K) (e : t ∈ [0,x,y,x+y]) :
        grid x y n (fun u => f (front t u))=grid x y n (fun u => g (front t u)) := by
      apply ih
      intro u a;apply p
      intro i
      exact Fin.cases (motive:=fun i => front t u i ∈ [0,x,y,x+y])
        (by simpa [front] using e) (fun j => by simpa [front] using a j) i
    simp only [grid,orbit]
    rw [h 0 (by simp),h x (by simp),h y (by simp),h (x+y) (by simp)]

theorem orbit_right (x y z : K) (f : K → K) :
    orbit x y (fun t => f t*z) = orbit x y f*z := by unfold orbit;grind

theorem grid_mono (x y : K) (e : Fin n → Nat) :
    grid x y n (monomial e)=delta x y ^ n * coefficient (quad x y) (delta x y) e := by
  induction n with
  | zero => simp only [grid,monomial,coefficient,separated,Semiring.pow_zero,Semiring.one_mul]
  | succ n ih =>
    let v := fun i : Fin n => e i.succ
    have a (t : K) (u : Fin n → K) : monomial e (front t u)=t^(e 0)*monomial v u := by
      simp [monomial,front,separated,v]
    have d : coefficient (quad x y) (delta x y) e =
        cubic (quad x y) (delta x y) (e 0) * coefficient (quad x y) (delta x y) v := rfl
    simp only [grid,a,grid_scale,d]
    rw [orbit_right x y _ (fun t => t^(e 0)),power_sum,ih,Semiring.pow_succ];grind

end Xinghan.Marked.Residue
