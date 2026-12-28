import FifteenTwentySix

/-!
给原来的两半同时接横档。对旧的每份相容赋值，若端点颜色都不同，
新增标记的两次原始形式求值相加，恰好得到三对色差之积乘旧值。
每个旧项的颜色次序可以不同，E₂ 和 Δ 必须来自同一套根。
-/

namespace Xinghan.Marked
variable {R : Type} [Lean.Grind.CommRing R] [Lean.Grind.IsCharP R 2]

def altProduct (p q s : R) := (p+q)*(p+s)*(q+s)

theorem alt_at_origin (p q s : R) :
    altProduct p q s = (p+q+s)*(p*q+p*s+q*s) + p*q*s := by
  unfold altProduct
  grind

theorem zip_two_dots (m x y z : R) :
    m*(x+y)*(z*z) + (x*y+x*z+y*z)*(m*(x+y)) = altProduct x y z * m := by
  unfold altProduct
  grind

theorem alt_zero_on_equal (m x : R) :
    m*(x+x) = 0 ∧ m*x + m*x = 0 := by grind

structure RungTerm (R : Type) where
  weight : R
  left : R
  right : R
  third : R

def pairsOn (e δ : R) (u : RungTerm R) :=
  u.left*u.right+u.left*u.third+u.right*u.third = e ∧
  altProduct u.left u.right u.third = δ

def carriedTerm (u : RungTerm R) := u.weight*(u.left+u.right)
def markedTwice (u : RungTerm R) := carriedTerm u * (u.third*u.third)

theorem alt_sum (us : List (RungTerm R)) (e δ : R) (p : ∀ u ∈ us, pairsOn e δ u) :
    (us.map markedTwice).sum + e*(us.map carriedTerm).sum =
      δ*(us.map RungTerm.weight).sum := by
  induction us with
  | nil => simp; grind
  | cons u t ih =>
    have k := zip_two_dots u.weight u.left u.right u.third
    obtain ⟨a,b⟩ := p u List.mem_cons_self
    rw [a,b] at k
    have j := ih (fun i m => p i (List.mem_cons_of_mem _ m))
    simp only [List.map_cons,List.sum_cons]
    have s : markedTwice u + e*carriedTerm u = δ*u.weight := k
    grind

theorem weighted_pair (us : List (RungTerm R)) :
    (us.map carriedTerm).sum =
      (us.map fun u => u.weight*u.left).sum + (us.map fun u => u.weight*u.right).sum := by
  induction us with
  | nil => simp; grind
  | cons u t ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    have e : carriedTerm u = u.weight*u.left + u.weight*u.right := by
      unfold carriedTerm
      grind
    grind

theorem linear_invariant (a x : R) (stable : a*(x+1) = a*x) : a = 0 := by grind

theorem exactly_delta (us : List (RungTerm R)) (e δ : R) (p : ∀ u ∈ us, pairsOn e δ u)
    (a x : R) (once : (us.map carriedTerm).sum = a*x) (stable : a*(x+1) = a*x)
    (ok : (us.map RungTerm.weight).sum = 1) :
    (us.map markedTwice).sum = δ := by
  have h := alt_sum us e δ p
  have z := linear_invariant a x stable
  rw [once,z,ok] at h
  grind

theorem delta_gf4 :
    (1+Q.exp .a)*((1:Q)+Q.exp .b)*(Q.exp .a+Q.exp .b) = 1 := by decide

end Xinghan.Marked
