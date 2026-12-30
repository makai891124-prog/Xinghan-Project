import RimProbeFieldLinks

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {m : V → ℕ}

variable {R : V → V → Prop} {S : Finset V} {x a : V} {p : Fin 5 → V}


variable [Fintype V]

lemma FullFan.port_size (h : FullFan R x p) (w : MaximalNet R S) :
    (arcPorts R (S.erase x)).card + 8 = 3 * Fintype.card ↥(S.erase x) := by
  have t := h.edge_budget w
  have u := arcPorts.size w.simple (S.erase x)
  rw [Fintype.card_coe]
  omega

theorem FullFan.seven_dots (h : FullFan R x p) (w : MaximalNet R S)
    {U : Finset (↥(S.erase x) → Hue)} (s : SwapFamily (arcPorts R (S.erase x)) U)
    (b : Hue ≃ K) {m : ↥(S.erase x) → ℕ} (d : (∑ v, m v) ≤ 7) :
    fieldMoment (arcPorts R (S.erase x)) U m b = 0 :=
  s.field_seven b (h.port_size w) d

theorem FullFan.eight_dots (h : FullFan R x p) (w : MaximalNet R S)
    {U : Finset (↥(S.erase x) → Hue)} (s : SwapFamily (arcPorts R (S.erase x)) U)
    (l : Injective z) {y : Hue → K} (t : Injective y) {m : ↥(S.erase x) → ℕ}
    (d : (∑ v, m v) = 8) :
    colourMoment (arcPorts R (S.erase x)) U m z * hueDelta y ^ (S.erase x).card =
    colourMoment (arcPorts R (S.erase x)) U m y * hueDelta z ^ (S.erase x).card := by
  simpa only [Fintype.card_coe] using s.at_eight l t (h.port_size w) d
end Frontier

end Xinghan.Plane
