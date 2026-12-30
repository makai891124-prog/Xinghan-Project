import RimProbeFieldFan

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


def huePower (b : Hue ≃ K) (d : ℕ) := ∑ c, b c ^ d

lemma hueSize : Fintype.card Hue = 4 := by decide

lemma huePower.silent (b : Hue ≃ K) (d : ℕ) (r : d < 3) : huePower b d = 0 := by
  let W := fun _ : Unit => d
  let e : Equiv (Unit → Hue) Hue :=
    ⟨fun f => f (),fun c _ => c,fun _ => rfl,fun _ => rfl⟩
  have l := (legalPanel.closed (∅ : Finset (Unit × Unit))).field_vanish
    (m:=W) b (by simpa [W] using r)
  have u : legalPanel (∅ : Finset (Unit × Unit)) = Finset.univ := by
    ext; simp [legalPanel,edgeLegal]
  have t : fieldMoment ∅ (legalPanel ∅) W b = ∑ c, b c ^ d := by
    unfold fieldMoment
    rw [u]
    apply Fintype.sum_equiv e
    intro f
    simp [spotReading,edgeReading,e,W]
  exact t.symm.trans l

theorem huePower.four (b : Hue ≃ K) : (4 : K) = 0 := by
  have l := huePower.silent b 0 (by decide)
  simpa [huePower,hueSize] using l

theorem huePower.two (b : Hue ≃ K) : (2 : K) = 0 := by
  have t : (2:K)*2 = 0 := (by rw [show (2 : K)*2 = 4 by ring,huePower.four b])
  exact (mul_eq_zero.mp t).elim id id

theorem huePower.plus (b : Hue ≃ K) (x : K) : x + x = 0 := by
  rw [←two_mul,huePower.two b,zero_mul]

lemma huePower.minus (b : Hue ≃ K) (x y : K) : x-y = x+y := by
  have t : y = -y := eq_neg_of_add_eq_zero_left (huePower.plus b y)
  rw [sub_eq_add_neg,←t]
end Frontier

end Xinghan.Plane
