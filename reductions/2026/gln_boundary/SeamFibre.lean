import SeamRigid

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)
variable {m k : ℕ}
open Classical

/-! Reverse the quantifiers on the two interiors by a *pair* of invertible
transforms. The seam marking stays identical throughout the equivalence. -/

def fibre (s : Side n m) (t : Side n k) (y : Word m) (z : Word k) : Table K n :=
  fun x => if s.Proper x y ∧ t.Proper x z then 1 else 0

def reading (s : Side n m) (t : Side n k) (a : Word m) (b : Word k) (d : Word n) : K :=
  p.moment (fun x => p.response s a x * p.response t b x) d

theorem double_moment (s : Side n m) (t : Side n k)
    (a : Word m) (b : Word k) (d : Word n) :
    p.reading s t a b d =
      p.moment (fun y => p.moment (fun z => p.moment (fibre s t y z) d) b) a := by
  simp only [reading,moment,response,fibre,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  by_cases hs : s.Proper x y <;> by_cases ht : t.Proper x z <;> simp [hs,ht]
  ring

lemma any_moment (f : Table K n) :
    (∃ d, p.moment f d ≠ 0) ↔ ∃ x, f x ≠ 0 := by
  constructor
  · rintro ⟨d,hd⟩
    by_contra! h
    exact hd (by simp [moment,h])
  · rintro ⟨x,hx⟩
    by_contra! h
    exact hx (p.all_zero f h x)

theorem fibre_test (s : Side n m) (t : Side n k) (d : Word n) :
    (∃ a b, p.reading s t a b d ≠ 0) ↔
      ∃ y z, p.moment (fibre s t y z) d ≠ 0 := by
  simp only [p.double_moment]
  rw [exists_comm]
  simp only [p.any_moment]
  rw [exists_comm]
  simp only [p.any_moment]

theorem fibre_single {s : Side n m} {t : Side n k} {y : Word m} {z : Word k}
    {x : Word n} (h : s.Proper x y ∧ t.Proper x z)
    (hu : ∀ u, s.Proper u y → t.Proper u z → u = x) (d : Word n) :
    p.moment (fibre s t y z) d = p.mark d x := by
  rw [moment,Fintype.sum_eq_single x]
  · simp [fibre,h]
  · intro u hx
    have hn : ¬(s.Proper u y ∧ t.Proper u z) := fun k => hx (hu u k.1 k.2)
    simp [fibre,hn]

theorem fibre_plain (s : Side n m) (t : Side n k) :
    (∃ a b, p.reading s t a b (fun _ => 0) ≠ 0) ↔
      ∃ y z, Odd (Finset.univ.filter fun x => s.Proper x y ∧ t.Proper x z).card := by
  rw [p.fibre_test]
  apply exists_congr
  intro y
  apply exists_congr
  intro z
  simp only [moment,fibre,mark,Fin.val_zero,pow_zero,Finset.prod_const_one,mul_one,
    ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [p.natBit]
  simp

end Palette
end Xinghan.Boundary
