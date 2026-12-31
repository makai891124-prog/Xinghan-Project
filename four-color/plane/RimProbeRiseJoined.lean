import RimProbeRiseArcs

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

lemma closestSolo.cover (m : CriticalNet R S) (p : closestSolo R z t x y u v)
    (a : i = x ∨ i = y) (k : j ∈ edits z t) : connect (forceArc R z t) i j := by
  obtain ⟨_,q⟩ := p.fst.start m.simple a
  have c := CriticalNet.all_arcs m q p.snd
  have r := keepsArcs.reachable R z t i
  have h := copyOn.transfer m.simple q p.snd r (connect_refl _) c
  have d := p.small _ _ p.fst h rfl (copyOn.in_set
    (c _ _ (.inl rfl) (.inl rfl)) z t)
  exact edits.unchanged d k

theorem closestSolo.through (m : CriticalNet R S) (p : closestSolo R z t x y u v)
    (a : i = x ∨ i = y) (d : j = u ∨ j = v) (k : w ∈ edits z t) :
    connect (forceArc R z t) i w ∧ connect (forceArc R z t) w j :=
  ⟨p.cover m a k,forceArc.reverse m.simple
    (p.swap.cover m d (by rw [edits.swap z t];exact k))⟩

end Frontier

end Xinghan.Plane
