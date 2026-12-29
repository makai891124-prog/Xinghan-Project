import FifteenResidueTerms

/-!
每个盘或横档贡献一个二元线性式。每个实际圆点贡献平移过的线性式的平方。上、下半部共用同一个自由坐标表。
-/
namespace Xinghan.Marked.Residue
open Lean.Grind
variable {n : Nat} {K : Type} [Field K] [IsCharP K 2]

abbrev Row (n : Nat) := List (Fin n)

def read (u : Fin n → K) : Row n → K
  | [] => 0
  | i::l => u i + read u l

def variableAt (K : Type) [One K] (i : Fin n) : Terms K n :=
  [(1,fun j => if i=j then 1 else 0)]

omit [IsCharP K 2] in
theorem singleton (u : Fin n → K) (i : Fin n) :
    monomial (fun j => if i=j then 1 else 0) u=u i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have nz (j : Fin n) : (0 : Fin (n+1))≠j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp [nz,monomial,separated,Semiring.pow_one,Semiring.pow_zero,ones,Semiring.mul_one]
    have t := ih (fun r => u r.succ) j
    simp only [monomial] at t
    have nz : j.succ≠(0:Fin (n+1)) := Fin.succ_ne_zero j
    simp [nz,monomial,separated,Semiring.pow_zero,Semiring.one_mul,t]

def linearForm (K : Type) [Field K] : Row n → Terms K n
  | [] => []
  | i::l => variableAt K i ++ linearForm K l

theorem form_eval (u : Fin n → K) (r : Row n) : eval u (linearForm K r)=read u r := by
  induction r with
  | nil => rfl
  | cons i r ih =>
    rw [linearForm,append,ih,read]
    simp only [variableAt,eval,singleton,Semiring.one_mul,Semiring.add_zero]

def factors (s : K) : List (Row n) → Terms K n
  | [] => term 1
  | i::l => product (term s ++ linearForm K i) (factors s l)

def payload (s : K) (rows dots : List (Row n)) :=
  product (factors 0 rows) (product (factors s dots) (factors s dots))

def factorValue (s : K) (u : Fin n → K) : List (Row n) → K
  | [] => 1
  | r::l => (s+read u r) * factorValue s u l

theorem factors_eval (s : K) (u : Fin n → K) (r : List (Row n)) :
    eval u (factors s r)=factorValue s u r := by
  induction r with
  | nil => exact constant _ _
  | cons a l ih => rw [factors,eval_product,append,constant,form_eval,ih,factorValue]

theorem payload_eval (s : K) (u : Fin n → K) (r m : List (Row n)) :
    eval u (payload s r m)=factorValue 0 u r*(factorValue s u m)^2 := by
  simp only [payload,eval_product,factors_eval];grind

end Xinghan.Marked.Residue
