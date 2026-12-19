import Conjectures.Goldbach.Hpi18vProjection

namespace Xinghan.ResidualPath
open Finset
noncomputable section
set_option maxHeartbeats 720000

def res (v : ℕ → ℕ → ℝ) (I : Finset ℕ) (a : ℕ → ℝ) (x : ℕ) : ℝ :=
  1 - ∑ i ∈ I, a i * v i x
def ip (X : Finset ℕ) (f g : ℕ → ℝ) : ℝ := ∑ x ∈ X, f x * g x
def en (X : Finset ℕ) (f : ℕ → ℝ) : ℝ := ∑ x ∈ X, f x ^ 2
def IsResidual (X I : Finset ℕ) (v : ℕ → ℕ → ℝ) (f : ℕ → ℝ) : Prop :=
  (∃ a, f = res v I a) ∧ (∀ i ∈ I, ip X f (v i) = 0)

theorem exists_residual (X I : Finset ℕ) (v : ℕ → ℕ → ℝ) :
    ∃ f, IsResidual X I v f ∧ ∀ a, en X f ≤ en X (res v I a) := by
  obtain ⟨a,ha,hb,_⟩ := Conjectures.Goldbach.Hpi18vProjection X I v
  exact ⟨res v I a,⟨⟨a,rfl⟩,ha⟩,hb⟩

variable {X I J K : Finset ℕ} {v : ℕ → ℕ → ℝ} {f g h : ℕ → ℝ}

theorem annihilate (hg : IsResidual X J v g) (sub : I ⊆ J) (a : ℕ → ℝ) :
    ip X g (res v I a) = ∑ x ∈ X, g x := by
  have ht : ∑ x ∈ X, ∑ i ∈ I, a i * (g x * v i x) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro i hi
    rw [← mul_sum]
    exact mul_eq_zero_of_right _ (hg.2 i (sub hi))
  unfold ip res
  simp only [mul_sub,mul_one,sum_sub_distrib,mul_sum]
  have eh : ∑ x ∈ X, ∑ i ∈ I, g x * (a i * v i x) = 0 := by
    rw [← ht]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [eh,sub_zero]

theorem shared (hf : IsResidual X I v f) (hg : IsResidual X J v g) (sub : I ⊆ J) :
    ip X g f = en X g := by
  obtain ⟨a,rfl⟩ := hf.1
  rw [annihilate hg sub a]
  have he : ip X g g = ∑ x ∈ X, g x := by
    obtain ⟨b,hb⟩ := hg.1
    have hi := annihilate hg (Subset.refl J) b
    rw [← hb] at hi
    exact hi
  simpa [ip,en,pow_two] using he.symm

theorem clock (hf : IsResidual X I v f) (hg : IsResidual X J v g) (sub : I ⊆ J) :
    en X (f-g) = en X f - en X g := by
  have hh := shared hf hg sub
  have he : en X (f-g) = en X f + en X g - 2 * ip X g f := by
    unfold en ip
    rw [← sum_add_distrib,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [Pi.sub_apply]
    ring
  linarith

theorem step_orthogonal (hf : IsResidual X I v f) (hg : IsResidual X J v g)
    (hh : IsResidual X K v h) (s : I ⊆ J) (t : J ⊆ K) :
    ip X (g-h) (f-g) = 0 := by
  have hr : ip X (g-h) (f-g) = ip X g f - ip X g g - ip X h f + ip X h g := by
    unfold ip
    rw [← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [Pi.sub_apply]
    ring
  rw [hr, shared hf hg s, shared hg hg (Subset.refl _),
    shared hf hh (s.trans t),shared hg hh t]
  ring

theorem rescaled (hf : IsResidual X I v f) (hg : IsResidual X J v g) (s : I ⊆ J)
    (a b : ℝ) :
    en X (fun x => a * f x - b * g x) =
      a^2 * en X f + b^2 * en X g - 2*a*b * en X g := by
  conv_rhs => rhs; rhs; rw [← shared hf hg s]
  unfold en ip
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring
end
end Xinghan.ResidualPath
