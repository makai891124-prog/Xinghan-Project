import FifteenCompassSharp

/-!
对任意整数坐标，把鞋带和的奇偶接到离散回路的正负积。这里允许重复经过点和边，直接用整数行列式和定义二倍代数面积。
-/
namespace Xinghan.Marked.Compass

open Exchange DASMobius DASFoundations

variable {S : Type} {s : List S} {r a b c i j : S} {n : Nat}
variable {w v g : S → S → Bool} {f d : S → Bool}

def low (x : Int) := decide (x%2 = 1)

theorem low_add (x y : Int) : low (x+y) = (low x ^^ low y) := by
  have u : x%2=0 ∨ x%2=1 := by omega
  have v : y%2=0 ∨ y%2=1 := by omega
  simp only [low,Int.add_emod x y 2]
  rcases u with k|k <;> rcases v with t|t <;> rw [k,t] <;> rfl

theorem low_sub (x y : Int) : low (x-y) = (low x ^^ low y) := by
  rw [← low_add]
  simp only [low,decide_eq_decide]
  omega

theorem low_mul (x y : Int) : low (x*y) = (low x && low y) := by
  have u : x%2=0 ∨ x%2=1 := by omega
  have v : y%2=0 ∨ y%2=1 := by omega
  simp only [low,Int.mul_emod x y 2]
  rcases u with k|k <;> rcases v with t|t <;> rw [k,t] <;> rfl

def det (x y : S → Int) (i j : S) := x i*y j - x j*y i

def projectPair (x y : S → Int) := pair (fun i => low (x i)) (fun i => low (y i))

theorem determinant (x y : S → Int) (i j : S) :
    projectPair x y i j = low (det x y i j) := by
  rw [det,low_sub,low_mul,low_mul]; rfl

def plusInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | k+1, f => plusInt k f + f k

theorem product_int (n : Nat) (f : Nat → Int) :
    signProd n (fun i => spin (low (f i))) = spin (low (plusInt n f)) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [signProd,plusInt,low_add,spin_xor,ih]

def cyclic (h : 0 < n) (p : Fin n → S) (i : Nat) := p ⟨i%n,Nat.mod_lt _ h⟩

def twiceArea (h : 0 < n) (p : Fin n → S) (x y : S → Int) :=
  plusInt n (fun i => det x y (cyclic h p i) (cyclic h p (i+1)))

theorem shoelace (h : 0 < n) (p : Fin n → S) (x y : S → Int) :
    holonomy (circuit h p (projectPair x y)) = spin (low (twiceArea h p x y)) := by
  rw [holonomy,twiceArea,← product_int]
  apply signProd_congr
  intro i m
  rw [dite_eq_left m,circuit,determinant]
  have z : (⟨i%n,Nat.mod_lt i h⟩ : Fin n) = ⟨i,m⟩ := Fin.ext (Nat.mod_eq_of_lt m)
  rw [cyclic,z]; rfl

end Xinghan.Marked.Compass
