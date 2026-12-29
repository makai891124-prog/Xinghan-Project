import FifteenResidueGrid

/-!
有限项表的顶次求和公式。乘法按指数相加，用未合并的表达式起步，因此重复项和任意次插入点都能处理。
-/
namespace Xinghan.Marked.Residue
open Lean.Grind
variable {n : Nat} {K : Type} [Field K] [IsCharP K 2]

abbrev Terms (K : Type) (n : Nat) := List (K × (Fin n → Nat))

def eval (u : Fin n → K) : Terms K n → K
  | [] => 0
  | (a,e)::l => a*monomial e u + eval u l

def top (d p : K) : Terms K n → K
  | [] => 0
  | (a,e)::l => a*coefficient d p e + top d p l

theorem whole (x y : K) (s : Terms K n) :
    grid x y n (fun t => eval t s)=delta x y ^ n * top (quad x y) (delta x y) s := by
  induction s with
  | nil =>
    have h := grid_scale x y 0 (fun _ : Fin n → K => (0:K))
    simpa only [eval,top,Semiring.zero_mul,Semiring.mul_zero] using h
  | cons a l ih =>
    obtain ⟨a,e⟩ := a
    simp only [eval,top,grid_sum,grid_scale]
    rw [grid_mono,ih];grind

def term (a : K) : Terms K n := [(a,fun _ => 0)]

omit [IsCharP K 2] in
theorem ones : separated n (fun _ => (1:K))=1 := by
  induction n <;> simp_all only [separated,Semiring.one_mul]

omit [IsCharP K 2] in
theorem constant (a : K) (u : Fin n → K) : eval u (term a)=a := by
  simp only [term,eval,monomial,Semiring.pow_zero,ones,Semiring.mul_one,Semiring.add_zero]

theorem append (p q : Terms K n) (u : Fin n → K) :
    eval u (p++q)=eval u p+eval u q := by
  induction p with
  | nil => simp only [List.nil_append,eval];grind
  | cons a l ih => obtain ⟨x,e⟩ := a;simp only [List.cons_append,eval,ih];grind

theorem sep_mul (u v : Fin n → K) :
    separated n (fun i => u i*v i)=separated n u*separated n v := by
  induction n with
  | zero => simp only [separated,Semiring.one_mul]
  | succ n ih =>
    simp only [separated]
    rw [ih (fun i => u i.succ) (fun i => v i.succ)];grind

theorem mult (e f : Fin n → Nat) (u : Fin n → K) :
    monomial (fun i => e i+f i) u=monomial e u*monomial f u := by
  simp only [monomial,Semiring.pow_add]
  exact sep_mul _ _

def shift (a : K) (e : Fin n → Nat) (q : Terms K n) :=
  q.map fun b => (a*b.1,fun i => e i+b.2 i)

def product : Terms K n → Terms K n → Terms K n
  | [],_ => []
  | (a,e)::l,q => shift a e q ++ product l q

theorem eval_shift (u : Fin n → K) (a e) (q : Terms K n) :
    eval u (shift a e q)=a*monomial e u*eval u q := by
  induction q with
  | nil => simp only [shift,List.map_nil,eval,Semiring.mul_zero]
  | cons b l ih =>
    obtain ⟨b,f⟩ := b
    change eval u ((a*b,fun i => e i+f i)::shift a e l)=_
    rw [eval,mult,ih,eval];grind

theorem eval_product (u : Fin n → K) (p q : Terms K n) :
    eval u (product p q)=eval u p*eval u q := by
  induction p with
  | nil => simp only [product,eval,Semiring.zero_mul]
  | cons a l ih =>
    obtain ⟨a,e⟩ := a
    rw [product,append,eval_shift,ih,eval];grind

end Xinghan.Marked.Residue
