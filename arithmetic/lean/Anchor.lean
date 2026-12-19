import Mathlib

namespace Xinghan.Anchor
noncomputable section
variable {ι κ : Type}

def fits (A : Submodule ℝ (ι → ℝ)) (x : ι → ℝ) : Prop :=
  ∃ a ∈ A, ∃ c : ℝ, c*1 = 1 ∧ ∀ i, a i + c*(1-x i) = 1

theorem test (A : Submodule ℝ (ι → ℝ)) (x : ι → ℝ) : fits A x ↔ x ∈ A := by
  constructor
  · rintro ⟨a, ha, c, hc, h⟩
    have hc' : c = 1 := by simpa using hc
    subst c
    have hx : x = a := by
      funext i
      linarith [h i]
    exact hx.symm ▸ ha
  · intro h
    exact ⟨x,h,1,by norm_num,fun i => by ring⟩

theorem complete (X : Set (ι → ℝ)) (B : Submodule ℝ (ι → ℝ)) :
    (∀ x ∈ X, fits B x) ↔ Submodule.span ℝ X ≤ B := by
  simp only [test, Submodule.span_le, Set.subset_def, SetLike.mem_coe]

theorem continuation (A B C : Submodule ℝ (ι → ℝ)) (h : A ≤ B) :
    A ⊔ C ≤ B ⊔ C := sup_le_sup h le_rfl
def tensors (A : Submodule ℝ (ι → ℝ)) (C : Submodule ℝ (κ → ℝ)) :
    Submodule ℝ (ι × κ → ℝ) :=
  Submodule.span ℝ {f | ∃ u : ι → ℝ, ∃ v : κ → ℝ,
      (u ∈ A ∨ u = 1) ∧ (v ∈ C ∨ v = 1) ∧ (u ∈ A ∨ v ∈ C) ∧
      f = fun p => u p.1 * v p.2}

theorem tensor_mono (A B : Submodule ℝ (ι → ℝ)) (C : Submodule ℝ (κ → ℝ)) (h : A ≤ B) :
    tensors A C ≤ tensors B C := by
  apply Submodule.span_mono
  rintro f ⟨u,v,hu,hv,ht,rfl⟩
  exact ⟨u,v,hu.imp_left (fun hx => h hx),hv,ht.imp_left (fun hx => h hx),rfl⟩

theorem product_test (X : Set (ι → ℝ)) (B : Submodule ℝ (ι → ℝ))
    (C : Submodule ℝ (κ → ℝ)) (h : ∀ x ∈ X, fits B x) :
    tensors (Submodule.span ℝ X) C ≤ tensors B C :=
  tensor_mono _ _ _ ((complete X B).mp h)

theorem quantitative (k r t a b : ℝ) (hk : 0 < k) (hr : 0 ≤ r)
    (hb : b^2 ≤ r*t) :
    k*t/(k+r) ≤ k*a^2 + (t+2*a*b+a^2*r) := by
  rw [div_le_iff₀ (by positivity : 0 < k+r)]
  nlinarith only [sq_nonneg ((k+r)*a+b),hb]

theorem repeat_zero {a : ℝ} (h : a+a=a) : a = 0 := by linarith

def val (t b r k : ℝ) : ℝ := t - b^2 / (k+r)

theorem minimum (k r t b a : ℝ) (hk : 0 < k) (hr : 0 ≤ r) :
    k*a^2 + (t+2*a*b+a^2*r) =
      val t b r k + (k+r)*(a+b/(k+r))^2 := by
  unfold val
  field_simp
  ring

theorem curvature (t b r : ℝ) (hr : 0 ≤ r) :
    2 * val t b r 2 - val t b r 1 - val t b r 3 =
        2*b^2 / ((1+r)*(2+r)*(3+r)) := by
  unfold val
  field_simp
  ring

theorem recover (t b r : ℝ) (hr : 0 ≤ r) :
    val t b r 1 + (val t b r 2 - val t b r 1)*(val t b r 3-val t b r 1) /
      (2*val t b r 2-val t b r 1-val t b r 3) = t := by
  rw [curvature t b r hr]
  by_cases h : b = 0
  · simp [val,h]
  unfold val
  field_simp
  ring

theorem polarization (a b h ab : ℝ) (hadd : ab=a+b+2*h) :
    (ab-a-b)/2 = h := by linarith
end
end Xinghan.Anchor
