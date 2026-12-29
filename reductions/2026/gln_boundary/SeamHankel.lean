import SeamTransport

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)
open Classical
open Matrix

/-! A Hankel table uses sums of probe exponents. Negate the second index to
    obtain the action by convolution. Both ranks are the integer number
    of nonzero positions of the original signal, even in characteristic 2. -/

abbrev FM (K : Type) (n : ℕ) := Matrix (Word n) (Word n) K

def fourier (n : ℕ) : FM K n := Matrix.of p.mark
def inverse (n : ℕ) : FM K n := Matrix.of fun x d => (p.mark d x)⁻¹

lemma mark_cancel (d x : Word n) : p.mark d x * p.mark (-d) x = 1 := by
  rw [← p.mark_add,add_neg_cancel]
  simp [mark]

lemma mark_neg (d x : Word n) : p.mark (-d) x = (p.mark d x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact p.mark_cancel _ _)

lemma mark_rev (d x : Word n) : (p.mark d x)⁻¹ = p.twist x * p.mark (turn d) x := by
  apply mul_left_cancel₀ (p.mark_ne d x)
  rw [mul_inv_cancel₀ (p.mark_ne _ _),mul_left_comm]
  simp only [twist,mark,turn,← Finset.prod_mul_distrib]
  symm
  apply Finset.prod_eq_one
  intro i _
  rw [← pow_add,show (d i).val + (d i).rev.val = 2 from by rw [Fin.val_rev]; omega,
    ← pow_succ',p.cube]

theorem forward_inverse (n : ℕ) : p.fourier n * p.inverse n = 1 := by
  ext d e
  rw [Matrix.mul_apply, Matrix.one_apply,← p.orthogonal]
  exact Finset.sum_congr rfl fun x _ => by
    simp only [fourier,inverse,of_apply,p.mark_rev]
    ring

theorem inverse_forward (n : ℕ) : p.inverse n * p.fourier n = 1 :=
  mul_eq_one_comm.mp (p.forward_inverse n)

def hankel (f : Table K n) : FM K n := Matrix.of fun a b => p.moment f (a+b)
def conv (f : Table K n) : FM K n := Matrix.of fun a b => p.moment f (a-b)

theorem conv_factor (f : Table K n) :
    p.conv f = p.fourier n * diagonal f * p.inverse n := by
  ext a b
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [Matrix.mul_diagonal]
  simp only [sub_eq_add_neg,p.mark_add,p.mark_neg,fourier,inverse,of_apply]
  ring

lemma conv_recover (f : Table K n) :
    diagonal f = p.inverse n * p.conv f * p.fourier n := by
  rw [p.conv_factor, ← Matrix.mul_assoc,← Matrix.mul_assoc,p.inverse_forward,one_mul,
      Matrix.mul_assoc,p.inverse_forward,mul_one]

lemma compress_rank (A B C : FM K n) : (A * B * C).rank ≤ B.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem conv_rank (f : Table K n) :
    (p.conv f).rank = Fintype.card {x // f x ≠ 0} := by
  rw [← Matrix.rank_diagonal]
  apply le_antisymm
  · rw [p.conv_factor]; exact compress_rank _ _ _
  · rw [p.conv_recover]; exact compress_rank _ _ _

theorem hankel_rank (f : Table K n) :
    (p.hankel f).rank = Fintype.card {x // f x ≠ 0} := by
  let e : Word n ≃ Word n := ⟨Neg.neg,Neg.neg,neg_neg,neg_neg⟩
  have eq : p.hankel f = reindex (Equiv.refl _) e (p.conv f) := by
    ext a b
    change p.moment f (a+b) = p.moment f (a - -b)
    rw [sub_neg_eq_add]
  rw [eq,Matrix.rank_reindex,p.conv_rank]

theorem conv_mul (f g : Table K n) :
    p.conv f * p.conv g = p.conv (f * g) := by
  rw [p.conv_factor,p.conv_factor,p.conv_factor]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (p.inverse _),
    p.inverse_forward,mul_one,Matrix.mul_assoc (p.fourier n) (diagonal f) (diagonal g),
    Matrix.diagonal_mul_diagonal]
  rfl

end Palette
end Xinghan.Boundary
