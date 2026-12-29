import SeamPeel
import SeamFibre
import SeamCut

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary


variable {n m k : ℕ} {K : Type} [Field K]
namespace Side

def insideShift (s : Side n m) (r : Fin s.vertices → D) : Word m :=
  fun e => r (s.owner (.inr (e,false))) + r (s.owner (.inr (e,true)))

def outsideShift (s : Side n m) (r : Fin s.vertices → D) : Word n :=
  fun i => r (s.post i)

end Side

namespace Palette
variable (p : Palette K)
open Classical

lemma mark_add (a b x : Word n) :
    p.mark (a+b) x = p.mark a x * p.mark b x := by
  simp only [mark,Pi.add_apply,Fin.val_add,p.power_reduce,pow_add,Finset.prod_mul_distrib]

lemma star_one {s : Side n m} {x : Word n} {y : Word m}
    (h : s.Proper x y) (v : Fin s.vertices) :
    ∏ i, p.c (s.atSlot x y v i) = 1 := by
  have he := (p.vertex_iff _).mpr (h v)
  rw [Fin.sum_univ_three,p.add_zero_iff] at he
  have hn : p.c (s.atSlot x y v 0) + p.c (s.atSlot x y v 1) ≠ 0 := he.symm ▸ p.nz _
  rw [Fin.prod_univ_three,← he,mul_assoc,p.vertex_product hn]

lemma pair_shift {s : Side n m} {x : Word n} {y : Word m} (h : s.Proper x y)
    (r : Fin s.vertices → D) :
    p.mark (s.outsideShift r) x * p.mark (s.insideShift r) y = 1 := by
  let w := fun e : Fin n ⊕ Fin m × Bool =>
    p.c (Sum.elim x (fun z => y z.1) e) ^ (r (s.owner e)).val
  have he := Equiv.prod_comp s.incidence w
  rw [Fintype.prod_prod_type,Fintype.prod_sum_type,Fintype.prod_prod_type] at he
  have hv (v : Fin s.vertices) : (∏ i, w (s.incidence (v,i))) = 1 := by
    change (∏ i, p.c (s.atSlot x y v i) ^ (r (s.incidence.symm (s.incidence (v,i))).1).val) = 1
    simp only [Equiv.symm_apply_apply]
    rw [Finset.prod_pow,p.star_one h,one_pow]
  have hw (e : Fin m) :
      (∏ b, w (.inr (e,b))) = p.c (y e) ^ (s.insideShift r e).val := by
    simp [w,Side.insideShift,Fin.val_add,p.power_reduce,pow_add,mul_comm]
  simp only [hv,hw,Finset.prod_const_one] at he
  exact he.symm

theorem response_shift (s : Side n m) (a : Word m) (x : Word n)
    (r : Fin s.vertices → D) :
    p.mark (s.outsideShift r) x * p.response s (a + s.insideShift r) x = p.response s a x := by
  rw [response,response,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  split
  next h =>
    rw [p.mark_add,mul_left_comm,p.pair_shift h,mul_one]
  next => rw [mul_zero]

theorem reading_shift (s : Side n m) (t : Side n k)
    (a : Word m) (b : Word k) (d : Word n) (r : Fin s.vertices → D) (u : Fin t.vertices → D) :
    p.reading s t (a + s.insideShift r) (b + t.insideShift u)
      (d + s.outsideShift r + t.outsideShift u) = p.reading s t a b d := by
  apply Finset.sum_congr rfl
  intro x _
  rw [p.mark_add,p.mark_add]
  calc
    _ = (p.mark (s.outsideShift r) x * p.response s (a + s.insideShift r) x) *
        (p.mark (t.outsideShift u) x * p.response t (b + t.insideShift u) x) *
        p.mark d x := by ring
    _ = _ := by rw [p.response_shift,p.response_shift]

end Palette
end Xinghan.Boundary
