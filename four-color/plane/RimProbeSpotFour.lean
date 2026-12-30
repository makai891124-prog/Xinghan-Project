import RimProbeSpotRange

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable [Fintype V]

theorem FullFan.four_sixes (h : FullFan R x p) (z : MaximalNet R S)
    (g : ∀ k, JointAt p R x k (q k))
    (s₁ : (friends R S (p 1)).card = 6) (s₂ : (friends R S (p 2)).card = 6)
    (s₃ : (friends R S (p 3)).card = 6) (s₄ : (friends R S (p 4)).card = 6)
    (n : (holes R x).card < 2880) :
    jointGap R x p q 4 0 = 0 ∨ jointGap R x p q 4 0 = 16 := by
  have a : rootLevel R x p = 16 ∧ jointGap R x p q 0 1 = 8 := h.gap_level z g (i:=0) s₁ n
  have b : jointGap R x p q 1 2 = 8 := (h.gap_level z g (i:=1) s₂ n).2
  have c : jointGap R x p q 2 3 = 8 := (h.gap_level z g (i:=2) s₃ n).2
  have d : jointGap R x p q 3 4 = 8 := (h.gap_level z g (i:=3) s₄ n).2
  have m := h.gap_loop z.toCriticalNet g
  rw [table5] at m
  let t := jointGap R x p q
  change 16 ∣ t 0 1 + t 1 2 + t 2 3 + t 3 4 + t 4 0 at m
  unfold t at m
  have l := h.gap_range z.toCriticalNet g 4 0
  omega

end Frontier

end Xinghan.Plane
