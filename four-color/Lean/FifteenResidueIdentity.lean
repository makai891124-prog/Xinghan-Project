import FifteenResidueBalance

/-!
同步秩公式。两端同值约束留下 n 个自由坐标，因子多重数满足胞腔关系时，顶次系数恰为判别式因子的秩次幂乘完整求值的平方。
-/
namespace Xinghan.Marked.Residue
open Lean.Grind
variable {n : Nat} {K : Type} [Field K] [IsCharP K 2]

def PowerLaw (x y : K) (disks : Nat) (rows : List (Row n)) (w : (Fin n → K) → K) :=
  ∀ t, onGrid x y t → Record x y disks (factorValue 0 t rows) (w t)

def evaluation (x y s : K) (w : (Fin n → K) → K) (marks : List (Row n)) :=
  grid x y n fun t => w t * factorValue s t marks

theorem cube_factor {x y : K} {r : Nat} {rows : List (Row n)} {w}
    (e : delta x y≠0) (good : PowerLaw x y r rows w) (s : K) (marks : List (Row n)) :
    delta x y ^ n * top (quad x y) (delta x y) (payload s rows marks) =
      delta x y ^ r * (evaluation x y s w marks)^2 := by
  unfold evaluation
  rw [← whole,← grid_square,← grid_scale]
  refine grid_congr _ _ _ _ ?_
  intro t h
  rw [payload_eval,exact_record e (good t h)]
  grind

/-- One factor of p for each independent constraint, irrespective of
    redundant comparisons. "count" has n surviving coordinates. -/
theorem rank_identity {x y : K} {r k : Nat} {rows : List (Row n)} {w}
    (e : delta x y≠0) (good : PowerLaw x y r rows w) (count : n+k=r)
    (s : K) (marks : List (Row n)) :
    top (quad x y) (delta x y) (payload s rows marks) =
       delta x y^k * (evaluation x y s w marks)^2 := by
  have f := cube_factor e good s marks
  rw [← count,Semiring.pow_add] at f
  have nz : delta x y^n ≠ 0 := fun h => e (Field.of_pow_eq_zero _ _ h)
  grind

theorem unique_root {a b p : K} (h : p≠0) (k : Nat) (e : p^k*a^2=p^k*b^2) : a=b := by
  have nz : p^k≠0 := fun bad => h (Field.of_pow_eq_zero _ _ bad)
  have z : (a+b)^2=0 := by grind
  have := Field.of_pow_eq_zero _ _ z
  grind

theorem candidate_iff {x y : K} {r k : Nat} {rows : List (Row n)} {w}
    (e : delta x y≠0) (good : PowerLaw x y r rows w) (count : n+k=r)
    (s : K) (marks : List (Row n)) (g : K) :
    top (quad x y) (delta x y) (payload s rows marks) = delta x y^k * g^2 ↔
      evaluation x y s w marks=g := by
  rw [rank_identity e good count]
  exact ⟨unique_root e k,fun h => by rw [h]⟩

end Xinghan.Marked.Residue
