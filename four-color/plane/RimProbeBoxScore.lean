import RimProbeBoxRow

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K : Type} [CommRing K]
variable {b : Hue ≃ K}

def bandScore (b : Hue ≃ K) (w : Fin 5 → Hue) (d : ℕ) :=
  ∑ z, (∑ i, ∑ j, ∑ k, ∑ l, ∑ m,
    bandRow (b (w 0)) (b (w 1)) (b (w 2)) (b (w 3)) (b (w 4)) (b z)
      (b i) (b j) (b k) (b l) (b m)) * (b z)^d

variable [IsDomain K] {w : Fin 5 → Hue}

theorem bandScore.zero (b : Hue ≃ K) (w : Fin 5 → Hue) :
    bandScore b w 0 = 0 := by
  simp only [bandScore,bandRow.total,pow_zero,mul_one,bandTrace.silent]

theorem bandScore.one (b : Hue ≃ K) (g : rimCycleOK w) :
    bandScore b w 1 = 1 := by
  simp only [bandScore,bandRow.total,pow_one,bandTrace.one]
  exact bandLead.proper b g

theorem bandScore.any (b : Hue ≃ K) (g : rimCycleOK w) :
    ∃ z i j k l m,
      bandRow (b (w 0)) (b (w 1)) (b (w 2)) (b (w 3)) (b (w 4)) (b z)
        (b i) (b j) (b k) (b l) (b m) ≠ 0 := by
  by_contra! v
  have e := bandScore.one b g
  simp [bandScore,v] at e
end Frontier

end Xinghan.Plane
