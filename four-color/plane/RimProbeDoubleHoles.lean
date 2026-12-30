import RimProbeTenMass

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


variable {s r : Fin 6} {t : Six}
variable {R L : V → V → Prop} {x v w y : V} {S K : Finset V} {f : V → Hue}

variable [Fintype V] (h : FullFan R x u) (z : MaximalNet R S)
    (a : (friends R S (u 4)).card = 5) (b : (friends R S (u 5)).card = 5)
include h z a b


theorem FullFan.twice_five :
    (holes R x).card = 2 * (holes R (u 4)).card ∧
    (holes R x).card = 2 * (holes R (u 5)).card := by
  have l := z.toCriticalNet
  have p := h.radial_five l a
  have q := h.radial_five l b
  have t := h.ten_mass l
  have v := h.pinned_pair z a b
  dsimp only [tripleCode,oddThree] at v
  unfold tripleMass at t
  omega

theorem FullFan.second_pair (c : (friends R S (u 1)).card = 5)
    (d : (friends R S (u 2)).card = 5) :
    let w := radial u (holes R x)
    w 1 = w 4 ∧ w 2 = w 4 ∧ w 0 = w 3 ∧ 2 * w 0 = 3 * w 4 ∧
    (holes R (u 1)).card = (holes R (u 4)).card ∧
    weightAt u (holes R x) tripleCode = weightAt u (holes R x) oddThree := by
  have k := h.pinned_pair z a b
  have r := h.radial_tie z.toCriticalNet c d (h.next_six 1)
  have m := h.radial_five z.toCriticalNet a
  have n := h.radial_five z.toCriticalNet c
  dsimp only at k ⊢
  omega

end Frontier

end Xinghan.Plane
