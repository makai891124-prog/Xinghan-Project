import SeamCompact

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)
open Classical
open Matrix
abbrev Short (K : Type) (n : ℕ) := Matrix (Retained n) (Retained n) K

/-! Exact operations on the compressed tables, without a rank cut-off. -/

def action (f : Table K n) : Short K n :=
  p.sampleMatrix n * diagonal (p.ordered f) * p.decoder n

lemma decoder_sample (n : ℕ) : p.decoder n * p.sampleMatrix n = 1 :=
  mul_eq_one_comm.mp (p.sample_decoder n)

lemma action_add (f g : Table K n) : p.action (f+g) = p.action f + p.action g := by
  have ho : p.ordered (f+g) = p.ordered f + p.ordered g := rfl
  have hd : diagonal (p.ordered f + p.ordered g) =
      diagonal (p.ordered f) + diagonal (p.ordered g) := by
    rw [Matrix.diagonal_add]
    rfl
  rw [action,action,action,ho,hd,Matrix.mul_add,Matrix.add_mul]

lemma action_mul (f g : Table K n) : p.action (f*g) = p.action f * p.action g := by
  rw [action,action,action,← Matrix.mul_assoc _ _ (p.decoder n),
    ← Matrix.mul_assoc _ _ (diagonal (p.ordered g)),
    Matrix.mul_assoc _ (p.decoder n) (p.sampleMatrix n),p.decoder_sample,mul_one,
    Matrix.mul_assoc _ (diagonal (p.ordered f)) (diagonal (p.ordered g)),
    Matrix.diagonal_mul_diagonal]
  rfl

lemma action_one (n : ℕ) : p.action (1 : Table K n) = 1 := by
  have he : diagonal (p.ordered (1 : Table K n)) = 1 := by
    ext i j
    rw [Matrix.one_apply,diagonal_apply]
    rfl
  rw [action,he,mul_one,p.sample_decoder]

lemma action_cube (f : Table K n) : p.action (f^3) = p.action f ^ 3 := by
  simp only [pow_succ,pow_zero,one_mul,p.action_mul]

lemma action_list {A : Type} (l : List A) (f : A → Table K n) :
    p.action (l.map f).prod = (l.map fun i => p.action (f i)).prod := by
  induction l with
  | nil => exact p.action_one _
  | cons _ _ ih => simp only [List.map_cons,List.prod_cons,p.action_mul,ih]

/-- Fixed change of basis for every signal of a given width. -/
def correction (n : ℕ) : Short K n := (p.decoder n)ᵀ * p.decoder n

theorem correct {f : Table K n} (h : p.Exact f) :
    p.smallHankel f * p.correction n = p.action f := by
  have ht : (p.sampleMatrix n)ᵀ * (p.decoder n)ᵀ = 1 := by
    rw [← Matrix.transpose_mul,p.decoder_sample,Matrix.transpose_one]
  rw [p.sample_factor h,correction,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (p.decoder n)ᵀ,ht,
    mul_one]
  rfl

theorem corrected_product {f g : Table K n} (hf : p.Exact f) (hg : p.Exact g) :
    p.smallHankel f * p.correction n * p.smallHankel g = p.smallHankel (f*g) := by
  have hfg : p.Exact (f*g) := fun x hx => by simp [hf x hx]
  rw [p.correct hf,p.sample_factor hg,p.sample_factor hfg,action]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (p.decoder n) (p.sampleMatrix n),
    p.decoder_sample,mul_one, Matrix.mul_assoc _ (diagonal (p.ordered f)) (diagonal (p.ordered g)),
    Matrix.diagonal_mul_diagonal]
  rfl

theorem action_rank {f : Table K n} (h : p.Exact f) :
    (p.action f).rank = Fintype.card {x // f x ≠ 0} := by
  have hr : diagonal (p.ordered f) = p.decoder n * p.action f * p.sampleMatrix n := by
    rw [action, ← Matrix.mul_assoc, ← Matrix.mul_assoc, p.decoder_sample, one_mul,
      Matrix.mul_assoc,p.decoder_sample,mul_one]
  rw [← p.support_order h,← Matrix.rank_diagonal]
  apply le_antisymm
  · rw [action]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [hr]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Palette
end Xinghan.Boundary
