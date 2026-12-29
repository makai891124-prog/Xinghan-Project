import SeamBinary

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)
open Classical
open Matrix

/-! Both Hankel axes can be pruned to the retained probes. This leaves
    the exact integer rank, including for a partially cancelled profile. -/

def portOrder (n : ℕ) : Retained n ≃ p.Valid n :=
  Fintype.equivOfCardEq (p.valid_size n).symm

def sampleMatrix (n : ℕ) : Matrix (Retained n) (Retained n) K :=
  Matrix.of fun a b => p.mark a.1 (p.portOrder n b).1

def decoder (n : ℕ) : Matrix (Retained n) (Retained n) K :=
  Matrix.of fun a b =>
    (p.readingsEquiv n).symm (fun j => if j=b then 1 else 0) (p.portOrder n a)

lemma readout_eq (u : p.Valid n → K) (d : Retained n) :
    p.readout u d = ∑ i, u (p.portOrder n i) * p.mark d.1 (p.portOrder n i).1 := by
  rw [readout,moment, ← Fintype.sum_subtype_add_sum_subtype (fun x => p.charge x = 0)]
  have hz : (∑ x : {x : Word n // ¬p.charge x = 0}, p.fill u x.1 * p.mark d.1 x.1) = 0 :=
    Finset.sum_eq_zero fun x _ => by simp [p.fill_exact u x.1 x.2]
  rw [hz,add_zero]
  exact (Equiv.sum_comp (p.portOrder n) (fun x => p.fill u x.1 * p.mark d.1 x.1)).symm.trans
    (Finset.sum_congr rfl fun _ _ => by rw [p.fill_valid])

theorem sample_decoder (n : ℕ) : p.sampleMatrix n * p.decoder n = 1 := by
  ext a b
  let u := (p.readingsEquiv n).symm (fun j => if j=b then 1 else 0)
  have he : p.readout u a = if a=b then 1 else 0 :=
    congrFun ((p.readingsEquiv n).apply_symm_apply _) a
  rw [p.readout_eq] at he
  rw [Matrix.mul_apply,Matrix.one_apply,← he]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def smallHankel (f : Table K n) : Matrix (Retained n) (Retained n) K :=
  Matrix.of fun a b => p.moment f (a.1+b.1)

def ordered (f : Table K n) := fun j : Retained n => f (p.portOrder n j).1

lemma sample_factor {f : Table K n} (h : p.Exact f) :
    p.smallHankel f = p.sampleMatrix n * diagonal (p.ordered f) * (p.sampleMatrix n)ᵀ := by
  ext a b
  rw [smallHankel,of_apply,moment,← Fintype.sum_subtype_add_sum_subtype (fun x => p.charge x = 0)]
  have hz : (∑ x : {x : Word n // ¬p.charge x = 0}, f x.1 * p.mark (a.1+b.1) x.1) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [h x.1 x.2,zero_mul]
  rw [hz,add_zero,Matrix.mul_apply]
  refine (Equiv.sum_comp (p.portOrder n)
    (fun x => f x.1 * p.mark (a.1+b.1) x.1)).symm.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mul_diagonal,transpose_apply,sampleMatrix,ordered,of_apply,p.mark_add]
  ring

lemma support_order {f : Table K n} (h : p.Exact f) :
    Fintype.card {i // p.ordered f i ≠ 0} = Fintype.card {x // f x ≠ 0} := by
  apply Fintype.card_congr
  refine Equiv.ofBijective
    (fun i : {i // p.ordered f i ≠ 0} => (⟨(p.portOrder n i.1).1,i.2⟩ : {x // f x ≠ 0})) ?_
  constructor
  · intro i j e
    exact Subtype.ext ((p.portOrder n).injective (Subtype.ext (congrArg (fun u : {x // f x ≠ 0} => u.1) e)))
  · rintro ⟨x,hx⟩
    have hv : p.charge x = 0 := Classical.byContradiction fun hn => hx (h x hn)
    obtain ⟨i,hi⟩ := (p.portOrder n).surjective ⟨x,hv⟩
    exact ⟨⟨i,by simpa [ordered,hi] using hx⟩,Subtype.ext (congrArg (fun u : p.Valid n => u.1) hi)⟩

theorem small_rank {f : Table K n} (h : p.Exact f) :
    (p.smallHankel f).rank = Fintype.card {x // f x ≠ 0} := by
  have he := mul_eq_one_comm.mp (p.sample_decoder n)
  have ht : (p.sampleMatrix n)ᵀ * (p.decoder n)ᵀ = 1 := by
    rw [← Matrix.transpose_mul,he,Matrix.transpose_one]
  have hr : diagonal (p.ordered f) = p.decoder n * p.smallHankel f * (p.decoder n)ᵀ := by
    rw [p.sample_factor h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, one_mul,
      Matrix.mul_assoc,ht,mul_one]
  rw [← p.support_order h,← Matrix.rank_diagonal]
  apply le_antisymm
  · rw [p.sample_factor h]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [hr]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

end Palette
end Xinghan.Boundary
