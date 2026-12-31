import RimProbeRiseLevel

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}

def stepPaint (R : V → V → Prop) (z : S → Hue) (σ : Hue → Hue) (x y : S) : Prop :=
  R x y ∧ σ (z x) = z y

def priorHue (v : Hue) : Hue := (v.1 ^^ (!v.2),!v.2)

lemma priorHue.iff : ∀ u v, priorHue u = v ↔ hueStep u v = 1 := by decide

lemma priorHue.period : ∀ u, priorHue (priorHue (priorHue (priorHue u))) = u := by decide

lemma FlatPrint.label (p : FlatPrint R S G k) (a d : D) :
    p.tag a = p.tag d ↔ G.cface a d :=
  ⟨fun m => (p.draw.region _ _).mp (congrArg Subtype.val m),
    fun m => Subtype.ext ((p.draw.region _ _).mpr m)⟩

theorem FlatPrint.follow (p : FlatPrint R S G k)
    (b : connect (crestStep G (p.current z)) a d) :
    connect (stepPaint R z priorHue) (p.tag a) (p.tag d) := by
  induction b with
  | refl => exact connect_refl _
  | tail _ u ih =>
    rcases u with t|⟨t,rfl⟩
    · rw [←(p.label _ _).mpr t]
      exact ih
    exact connect_trans ih (connect_of_rel ⟨p.live _,(priorHue.iff _ _).mpr t⟩)

end Frontier

end Xinghan.Plane
