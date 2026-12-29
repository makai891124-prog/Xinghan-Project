import SeamGraph

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)


/-! Port operators on a **finite** table. Their joint eigenvectors are
single words. No assertion about automorphic representations is needed. -/

def leg (i : Fin n) : Module.End K (Table K n) where
  toFun f x := p.c (x i) * f x
  map_add' f g := funext fun x => mul_add (p.c (x i)) (f x) (g x)
  map_smul' r f := funext fun x => mul_left_comm (p.c (x i)) r (f x)

@[simp] lemma leg_apply (i : Fin n) (f : Table K n) (x : Word n) :
    p.leg i f x = p.c (x i) * f x := rfl

lemma leg_commute (i j : Fin n) (f : Table K n) :
    p.leg i (p.leg j f) = p.leg j (p.leg i f) :=
  funext fun x => mul_left_comm (p.c (x i)) (p.c (x j)) (f x)

lemma leg_cycle (i : Fin n) (f : Table K n) :
    p.leg i (p.leg i (p.leg i f)) = f := by
  funext x
  simp only [leg_apply, ← mul_assoc]
  rw [show p.c (x i) * p.c (x i) * p.c (x i) = 1 by
    rw [← pow_two, ← pow_succ, p.cube], one_mul]

lemma leg_moment (i : Fin n) (f : Table K n) (d : Word n) :
    p.moment (p.leg i f) d = p.moment f (bump d i) := by
  apply Finset.sum_congr rfl
  intro x _
  rw [p.leg_apply, p.mark_bump, mul_assoc, mul_left_comm]

def projector (x : Word n) (f : Table K n) : Table K n :=
  fun y => (∏ i, (1 + (p.c (x i) + p.c (y i))^3)) * f y

lemma gate_value (a b : D) :
    1 + (p.c a + p.c b)^3 = if a = b then 1 else 0 := by
  by_cases he : a = b
  · simp [he,p.twice]
  have h : p.c a + p.c b ≠ 0 := fun e => he (p.injective ((p.add_zero_iff _ _).mp e))
  obtain ⟨i,hi⟩ := p.onto _ h
  rw [← hi,p.cube,p.twice,ite_eq_right he]

lemma projector_value (x y : Word n) (f : Table K n) :
    p.projector x f y = if x = y then f x else 0 := by
  simp only [projector,p.gate_value,Finset.prod_boole,Finset.mem_univ,true_implies]
  split
  next h => rw [one_mul,ite_eq_left (funext h),funext h]
  next h => rw [zero_mul,ite_eq_right (mt congrFun h)]

lemma spectral (x : Word n) (f : Table K n) :
    p.projector x f = ∑ d : Word n, (p.twist x * p.mark (turn d) x) •
      (fun y => p.mark d y * f y : Table K n) := by
  funext y
  rw [p.projector_value]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← mul_assoc, ← Finset.sum_mul,
    p.orthogonal_points]
  split <;> simp_all

theorem leg_eigen (x : Word n) (f : Table K n) :
    (∀ i, p.leg i f = p.c (x i) • f) ↔ f = p.projector x f := by
  constructor
  · intro h
    funext y
    rw [p.projector_value]
    split
    next e => rw [e]
    next ne =>
      by_contra hy
      apply ne
      funext i
      have he : p.c (y i) * f y = p.c (x i) * f y := congrFun (h i) y
      exact p.injective (mul_right_cancel₀ hy he.symm)
  · intro h i
    rw [h]
    funext y
    rw [p.leg_apply,Pi.smul_apply,p.projector_value]
    split
    next e => rw [e,smul_eq_mul]
    next => simp

end Palette
end Xinghan.Boundary
