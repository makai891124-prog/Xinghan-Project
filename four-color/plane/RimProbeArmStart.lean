import RimProbeArmShift

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K] [IsDomain K]
variable {E : Finset (V × V)} {v : V} {m p : V → ℕ} {b : Hue ≃ K}

variable [Fintype V]

def shiftTotal (b : Hue ≃ K) (E : Finset (V × V)) (v : V)
    (m p : V → ℕ) (d : ℕ) : K :=
  ∑ c, ∑ f : V → Hue, b c ^ d * spotReading (threeHere p v) b f * edgeReading E b f *
    spotReading m (fun i => b i + b c) f

lemma shiftTotal.move (b : Hue ≃ K) (E : Finset (V × V)) (v : V)
    (m : V → ℕ) (c : Hue) :
    (∑ f : V → Hue, b c ^ 0 * spotReading (threeHere (fun _ => 0) v) b f * edgeReading E b f *
      spotReading m (fun i => b i + b c) f) =
    ∑ f, (b (f v) + b c)^3 * (spotReading m b f * edgeReading E b f) := by
  symm
  apply Fintype.sum_bijective (shiftHue b (b c))
    (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨shiftHue.inj b _,rfl⟩)
  intro f
  have s : spotReading m (fun i => b i + b c) (shiftHue b (b c) f) = spotReading m b f := by
    simp only [spotReading,shiftHue.twice b]
  rw [s,threeHere.spots,shiftHue.edge]
  simp [spotReading,shiftHue]
  ac_rfl

theorem shiftTotal.start (b : Hue ≃ K) (E : Finset (V × V)) (v : V) (m : V → ℕ) :
    shiftTotal b E v m (fun _ => 0) 0 = fieldMoment E (legalPanel E) m b := by
  unfold shiftTotal
  simp only [shiftTotal.move]
  rw [Finset.sum_comm,fieldMoment.every]
  apply Finset.sum_congr rfl
  intro f _
  rw [←Finset.sum_mul,huePower.translate b (b (f v)) (fun a => a^3)]
  change huePower b 3 * _ = _
  rw [huePower.three,one_mul]
end Frontier

end Xinghan.Plane
