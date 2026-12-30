import RimProbeFieldCube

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


theorem huePower.three (b : Hue ≃ K) : huePower b 3 = 1 := by
  let L := Finset.univ.erase (b.symm 0)
  have t (i) (u : i ∈ L) : b i ≠ 0 := by
    intro m
    exact (Finset.mem_erase.mp u).1 (b.injective (m.trans (b.apply_symm_apply _).symm))
  have g : L.card = 3 := by simp [L]
  have w : (∑ i ∈ L, b i ^ 3) = ∑ _i ∈ L, (1:K) :=
    Finset.sum_congr rfl (fun i y => huePower.cube b (t i y))
  unfold huePower
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ (b.symm 0)),w,b.apply_symm_apply]
  simp only [zero_pow (by decide : (3:ℕ) ≠ 0),zero_add,Finset.sum_const,g,nsmul_eq_mul,mul_one]
  have q : (3:K) = 1 := by rw [show (3:K) = 2+1 by ring,huePower.two b,zero_add]
  simpa using q

lemma huePower.high (b : Hue ≃ K) (n : ℕ) :
    huePower b (4+n) = huePower b (1+n) := by
  unfold huePower
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add,pow_add,huePower.frobenius b,pow_one]

lemma huePower.silent4 (b : Hue ≃ K) : huePower b 4 = 0 :=
  (huePower.high b 0).trans (huePower.silent _ _ (by decide))

lemma huePower.silent5 (b : Hue ≃ K) : huePower b 5 = 0 :=
  (huePower.high b 1).trans (huePower.silent _ _ (by decide))
end Frontier

end Xinghan.Plane
