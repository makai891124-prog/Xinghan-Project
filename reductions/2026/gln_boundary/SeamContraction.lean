import SeamPhase

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)
variable {m : ℕ}

/-! Collect the two occurrences of every interior edge before summing it out. -/

lemma group_slots (s : Side n m) (t : Fin s.vertices → Phase) (x : Word n) (y : Word m) :
    (∏ v, p.amplitude (t v) (s.atSlot x y v)) =
      (∏ i, p.c (x i) ^ ((s.rim t i).val + 2)) *
       ∏ e, p.c (y e) ^ ((s.ends t true e).val + (s.ends t false e).val + 4) := by
  let g := fun a : Fin s.vertices × D =>
    p.c (s.atSlot x y a.1 a.2) ^ ((heights (t a.1) a.2).val + 2)
  have he := Equiv.prod_comp s.incidence.symm g
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_prod_type] at he
  refine he.symm.trans ?_
  simp only [g, Side.atSlot, s.incidence.apply_symm_apply, Fintype.prod_bool, Sum.elim_inl,
    Sum.elim_inr,Side.rim,Side.ends,Side.readHeight]
  congr 1
  exact Finset.prod_congr rfl fun e _ => by rw [← pow_add]; congr 1; omega

def rimPower (s : Side n m) (t : Fin s.vertices → Phase) (d : Word n) (i : Fin n) :=
  (s.rim t i).val + (d i).val + 4

def corePower (s : Side n m) (t : Fin s.vertices → Phase) (a : Word m) (e : Fin m) :=
  (s.ends t true e).val + (s.ends t false e).val + (a e).val + 4

def cornerProduct (s : Side n m) (t : Fin s.vertices → Phase) (d : Word n) (a : Word m) :=
  (∏ i, ∑ z, p.c z ^ (rimPower s t d i)) * ∏ e, ∑ z, p.c z ^ (corePower s t a e)

def readSide (s : Side n m) (a : Word m) (d : Word n) : K :=
  p.moment (fun x => p.response s a x * p.twist x ^ 2) d

lemma row_product (s : Side n m) (t : Fin s.vertices → Phase) (d : Word n) (x : Word n) :
    (∏ i, p.c (x i) ^ ((s.rim t i).val + 2)) * p.twist x ^ 2 * p.mark d x =
    ∏ i, p.c (x i) ^ rimPower s t d i := by
  rw [twist,mark,← Finset.prod_pow, ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [← pow_add,← pow_add,rimPower]; congr 1; omega

lemma col_product (s : Side n m) (t : Fin s.vertices → Phase) (a : Word m) (y : Word m) :
    (∏ e, p.c (y e) ^ ((s.ends t true e).val + (s.ends t false e).val + 4)) * p.mark a y =
    ∏ e, p.c (y e) ^ corePower s t a e := by
  rw [mark,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ => by rw [← pow_add,corePower]; congr 1; omega

lemma one_state (s : Side n m) (t : Fin s.vertices → Phase) (a : Word m) (d : Word n) :
    (∑ x, ∑ y, (∏ v, p.amplitude (t v) (s.atSlot x y v)) *
      p.mark a y * p.twist x ^ 2 * p.mark d x) = p.cornerProduct s t d a := by
  rw [cornerProduct,
    Fintype.prod_sum (κ := fun _ : Fin n => D) (fun i z => p.c z ^ rimPower s t d i),
    Fintype.prod_sum (κ := fun _ : Fin m => D) (fun e z => p.c z ^ corePower s t a e),
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [p.group_slots,← p.row_product,← p.col_product]
  ring

theorem contraction (s : Side n m) (a : Word m) (d : Word n) :
    p.readSide s a d = ∑ t, p.cornerProduct s t d a := by
  classical
  have he (x : Word n) (y : Word m) :
      (if s.Proper x y then p.mark a y else 0) =
      (∑ t : Fin s.vertices → Phase, ∏ v, p.amplitude (t v) (s.atSlot x y v)) * p.mark a y := by
    rw [← p.global_transform]
    split <;> simp
  simp only [readSide,moment,response,he,Finset.sum_mul,← p.one_state]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin s.vertices → Phase))
    (t := Finset.univ (α := Word n))]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]

end Palette
end Xinghan.Boundary
