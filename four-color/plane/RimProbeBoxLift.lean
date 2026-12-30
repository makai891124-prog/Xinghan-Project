import RimProbeBoxCombine

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I K : Type} [CommRing K]
variable {E : Finset (V × V)} {p : I → Fin 5 → V}
variable {b : Hue ≃ K}

abbrev SixHues := Hue × Hue × Hue × Hue × Hue × Hue

def packBeads (x : SixHues) : InSpot → Hue
  | none => x.1
  | some i => beadRow x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 i

def sixBeads : SixHues ≃ (InSpot → Hue) where
  toFun := packBeads
  invFun a := (a none,a (some 0),a (some 1),a (some 2),a (some 3),a (some 4))
  left_inv _ := rfl
  right_inv a := by
    funext v
    rcases v with _|j
    · rfl
    revert j
    apply five_all
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def centerDots (d : ℕ) : InSpot → ℕ
  | none => d
  | some _ => 0

lemma centerDots.spots (b : Hue ≃ K) (d : ℕ) (a : InSpot → Hue) :
    spotReading (centerDots d) b a = b (a none)^d := by
  unfold spotReading
  rw [Fintype.prod_option]
  simp [centerDots]

theorem localTrace.score (b : Hue ≃ K) (w : Fin 5 → Hue) (d : ℕ) :
    localTrace b w (centerDots d) = bandScore b w d := by
  unfold localTrace
  rw [←Equiv.sum_comp sixBeads]
  unfold bandScore
  simp only [centerDots.spots,Finset.sum_mul]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_comm]
  rfl
end Frontier

end Xinghan.Plane
