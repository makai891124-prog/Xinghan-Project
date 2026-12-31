import RimProbeRiseHall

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

/-- Even if several improvements share intermediate vertices, each
    requires a different reachable old agreement that it can lose. -/
theorem closestSolo.reserve (m : Neighbours R) (p : closestSolo R z t x y u v)
    (c : soloPaint R l u v) (a : l u = t u) :
    ∃ f : gains z t l → S, Injective f ∧
      ∀ i, f i ∈ gains z l t ∧ connect (forceArc R t l) i.val (f i) :=
  reserve_by_closure _ _ _ (fun _ h => p.path_cost m c h a)

theorem closestSolo.cycles (m : Neighbours R) (p : closestSolo R z t x y u v)
    (g : Injective σ) (q : σ (t u) = t u) :
    ∃ f : gains z t (σ ∘ t) → S, Injective f ∧
      ∀ i, f i ∈ gains z (σ ∘ t) t ∧ connect (stepPaint R t σ) i.val (f i) :=
  p.reserve m (p.snd.rename g) q

end Frontier

end Xinghan.Plane
