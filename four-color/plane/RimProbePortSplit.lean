import RimProbePortFill

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Canopy Kempe Xinghan.Cuts
variable {w r u : Fin 5 → Hue} {a b c d e : Hue} {i j s : Fin 5}
variable {V : Type} {R : V → V → Prop} {x : V} {p : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue}

def starPorts (u : Fin 5 → Hue) (i : Fin 5) := u (2*i)

lemma starPorts.turn (w : Fin 5 → Hue) : starPorts (portLabel w) = portLabel (pentagram w) :=
  funext fun i => (pentagram.read w i).symm

theorem ringFills.other (h : goodWord w) :
    (∃ r, ringFills (starPorts (portLabel w)) r) ↔ Surjective w := by
  rw [starPorts.turn,ringFills.test,pentagram.interchange h,not_not]

theorem ringFills.dichotomy (h : goodWord w) :
    ((∃! r, ringFills (portLabel w) r) ∧ ¬∃ r, ringFills (starPorts (portLabel w)) r) ∨
    ((∃! r, ringFills (starPorts (portLabel w)) r) ∧ ¬∃ r, ringFills (portLabel w) r) := by
  by_cases q : Surjective w
  · obtain ⟨r,k⟩ := (ringFills.other h).mpr q
    right
    refine ⟨⟨r,k,?_⟩,fun e => ringFills.test.mp e q⟩
    rw [starPorts.turn] at k ⊢
    exact fun _ b => ringFills.unique (pentagram.good h) b k
  obtain ⟨r,k⟩ := ringFills.test.mpr q
  exact .inl ⟨⟨r,k,fun _ b => ringFills.unique h b k⟩,fun e => q ((ringFills.other h).mp e)⟩

theorem ringFills.not_both (h : goodWord w)
    (q : ringFills (portLabel w) u) (t : ringFills (starPorts (portLabel w)) r) : False :=
  ringFills.test.mp ⟨_,q⟩ ((ringFills.other h).mp ⟨_,t⟩)
end Frontier

end Xinghan.Plane
