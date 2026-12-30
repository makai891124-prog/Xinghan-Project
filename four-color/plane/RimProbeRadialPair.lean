import RimProbePinnedSplit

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


theorem FullFan.pinned_pair :
    let T := holes R x
    let P := weightAt u T tripleCode
    let Q := weightAt u T oddThree
    let w := radial u T
    0 < P ∧ 0 < Q ∧ seqLace u T 1 = Q ∧ seqLace u T 2 = P ∧
    w 0 = P + 2*Q ∧ w 1 = 2*P ∧ w 2 = 2*Q ∧ w 3 = 2*P + Q ∧
    w 4 = P + Q ∧ w 5 = P + Q := by
  have l := z.toCriticalNet
  have v := h.six_holes l
  have p := h.force_triple l
  have q := (h.rotate_six 1).force_triple l
  unfold tripleCode at q
  rw [v.trioTurn1] at q
  have e := h.radial_tie l a b (h.next_six 4)
  have t : seqLace u (holes R x) 0 = 0 := by
    rw [seqLace,turn₆_zero]
    exact h.pair_blocks z a b
  exact ⟨p,q,v.six_balance.pinned e t⟩

theorem FullFan.two_heavier :
    let w := radial u (holes R x)
    w 4 = w 5 ∧ w 4 < w 0 ∧ w 4 < w 3 ∧ w 0 + w 3 = 3 * w 4 ∧ w 1 + w 2 = 2 * w 4 ∧
    w 0 < 2 * w 4 ∧ w 3 < 2 * w 4 := by
  have k := h.pinned_pair z a b
  dsimp only at k ⊢
  omega

end Frontier

end Xinghan.Plane
