import FifteenResidueForms

/-!
颜色出现次数与两个半边欧拉数相加。各项可以带负指数。先平方处理半数，最后统一消去整张网共同的幂因子。
-/
namespace Xinghan.Marked.Residue
open Lean.Grind
variable {n : Nat} {K : Type} [Field K] [IsCharP K 2]

structure Counts where
  a : Nat
  b : Nat
  c : Nat

structure Euler where
  a : Int
  b : Int
  c : Int

def balanced (r : Nat) (m : Counts) (k : Euler) :=
  2*k.a=(r:Int)-m.a ∧ 2*k.b=(r:Int)-m.b ∧ 2*k.c=(r:Int)-m.c

def powers (x y : K) (m : Counts) := x^m.a * y^m.b * (x+y)^m.c
def inverse (x y : K) (k : Euler) := x^(-k.a) * y^(-k.b) * (x+y)^(-k.c)

theorem nonzero (x y : K) (h : delta x y≠0) : x≠0 ∧ y≠0 ∧ x+y≠0 := by
  unfold delta at h; grind

theorem one_factor {m r : Nat} {k : Int} {x : K}
    (h : x≠0) (e : 2*k=(r:Int)-m) : x^m=x^r*(x^(-k))^2 := by
  have z : (m:Int)=(r:Int)+(-k + -k) := by omega
  rw [← Field.zpow_natCast,z,Field.zpow_add h,Field.zpow_add h,Field.zpow_natCast]
  grind

theorem compare_counts {r : Nat} {m k} {x y : K} (h : delta x y≠0)
    (p : balanced r m k) : powers x y m=delta x y ^ r * (inverse x y k)^2 := by
  obtain ⟨a,b,c⟩ := nonzero x y h
  unfold powers delta inverse
  rw [one_factor a p.1,one_factor b p.2.1,one_factor c p.2.2,
    CommSemiring.mul_pow,CommSemiring.mul_pow]
  grind

/-- A term of the geometric state sum. An invalid assignment vanishes on
    both sides. Otherwise m consists of actual multiplicities of the labels
    on disks and rungs, and k consists of signed half Euler characteristics. -/
def Record (x y : K) (r : Nat) (a w : K) :=
  (a=0 ∧ w=0) ∨ ∃ m k, balanced r m k ∧ a=powers x y m ∧ w=inverse x y k

theorem exact_record {x y : K} {r a w} (h : delta x y≠0)
    (b : Record x y r a w) : a=delta x y^r*w^2 := by
  rcases b with ⟨rfl,rfl⟩|⟨m,k,p,rfl,rfl⟩
  · grind
  exact compare_counts h p

theorem twice_degree {r m k} (p : balanced r m k) :
    2*(k.a+k.b+k.c) = 3*(r:Int)-(m.a+m.b+m.c : Nat) := by
  unfold balanced at p;omega

end Xinghan.Marked.Residue
