import RimProbeGridCover

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}
variable {I J H : Finset Hue} {r s : Hue}

theorem gridOrbit.small (W : Finset {c : Hue // c ≠ z x})
    (h : (W.biUnion (gridOrbit z t x)).card < W.card) :
    ((W.image Subtype.val)ᶜ).card +
      (insert (t x) (W.biUnion (gridOrbit z t x))).card ≤ 4 := by
  have b := Finset.card_insert_le (t x) (W.biUnion (gridOrbit z t x))
  rw [Finset.card_compl,Finset.card_image_of_injective _ Subtype.val_injective,hueSize]
  have e : W.card ≤ 4 := by
    have q := Finset.card_le_univ (W.image Subtype.val)
    rwa [Finset.card_image_of_injective _ Subtype.val_injective,hueSize] at q
  omega

theorem gridOrbit.tall (m : CriticalNet R S)
    (q : soloPaint R z x y) (k : soloPaint R t x y)
    (W : Finset {c : Hue // c ≠ z x}) :
    W.card ≤ (W.biUnion (gridOrbit z t x)).card := by
  by_contra! d
  exact m.failure (gridPick.colour m.simple m.names q k (anchor W)
    (Finset.mem_insert_self _ _) (outside t W) (small W d))

end Frontier

end Xinghan.Plane
