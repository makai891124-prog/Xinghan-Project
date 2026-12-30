import RimProbeSoloTable

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


variable {s r : Fin 6} {t : Six}
variable {R L : V → V → Prop} {x v w y : V} {S K : Finset V} {f : V → Hue}

theorem Saturated.radial_total (h : Saturated E u T) :
    ∑ s, radial u T s = 7 * tripleMass u T := by
  rw [show (Finset.univ : Finset (Fin 6)) = {0,1,2,3,4,5} from by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
  simp only [← add_assoc]
  exact h.six_balance.total_weight

variable [Fintype V]

theorem FullFan.ten_mass (h : FullFan R x u) (z : CriticalNet R S) :
    ((holes R x).card : ℤ) = 240 * tripleMass u (holes R x) := by
  have v := h.six_holes z
  have m := v.solo_total
  simp only [h.solo_count z,← Finset.mul_sum,v.radial_total] at m
  omega

theorem FullFan.radial_ceiling (h : FullFan R x u) (z : CriticalNet R S) (s : Fin 6) :
    radial u (holes R x) s < 2 * tripleMass u (holes R x) := by
  have m := h.six_holes z
  have e := m.radial_rule s
  have g := m.triple_shift s
  have p := (h.rotate_six s).force_triple z
  have k := six_nonnegative (turn₆ u s) (holes R x) laceCode
  unfold tripleMass at g
  unfold tripleCode at p
  unfold oddThree at e
  unfold tripleMass at e ⊢
  omega

theorem FullFan.more_than_five (h : FullFan R x u) (z : CriticalNet R S)
    (a : (friends R S (u s)).card = 5) :
    (holes R (u s)).card < (holes R x).card := by
  have w := h.radial_five z a
  have t := h.ten_mass z
  have m := h.radial_ceiling z s
  omega

end Frontier

end Xinghan.Plane
