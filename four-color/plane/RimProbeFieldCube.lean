import RimProbeFieldFour

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {m : V → ℕ}

variable {b : Hue ≃ K} {a : K}


lemma huePower.cube (b : Hue ≃ K) (h : a ≠ 0) : a^3 = 1 := by
  let L := Finset.univ.erase (b.symm 0)
  let q (c : Hue) := b.symm (a*b c)
  have j (c) : b (q c) = a*b c := b.apply_symm_apply _
  have r : Injective q := by
    intro i k m
    have o := congrArg b m
    rw [j,j] at o
    exact b.injective (mul_left_cancel₀ h o)
  have t (i) (u : i ∈ L) : b i ≠ 0 := by
    intro m
    exact (Finset.mem_erase.mp u).1 (b.injective (m.trans (b.apply_symm_apply _).symm))
  have s : L.image q = L := by
    apply Finset.eq_of_subset_of_card_le _ (Finset.card_image_of_injective _ r).ge
    refine Finset.image_subset_iff.mpr fun i u =>
      Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
    intro o
    have y := j i
    rw [o,b.apply_symm_apply] at y
    exact mul_ne_zero h (t i u) y.symm
  have g : L.card = 3 := by simp [L]
  have v : (∏ i ∈ L, b i) = a^3 * ∏ i ∈ L, b i := by
    calc
      _ = ∏ i ∈ L.image q, b i := by rw [s]
      _ = ∏ i ∈ L, b (q i) := Finset.prod_image r.injOn
      _ = _ := by simp only [j,Finset.prod_mul_distrib,Finset.prod_const,g]
  apply mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr t)
  rw [one_mul]
  exact v.symm

lemma huePower.frobenius (b : Hue ≃ K) (x : K) : x ^ 4 = x := by
  by_cases h : x = 0
  · simp [h]
  rw [show (4:ℕ) = 3+1 by decide,pow_succ,huePower.cube b h,one_mul]
end Frontier

end Xinghan.Plane
