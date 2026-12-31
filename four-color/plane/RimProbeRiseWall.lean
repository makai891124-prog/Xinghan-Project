import RimProbeRiseEdge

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

def twinChoice (z t l : S → Hue) : Prop :=
  ∀ i, l i = z i ∨ l i = t i

def crossedAll (R : V → V → Prop) (z t : S → Hue) (x y u v : S) :=
  ∀ i j, i = x ∨ i = y → j = u ∨ j = v → connect (forceArc R z t) i j

lemma copyOn.choice (z t : S → Hue) (U : S → Prop) : twinChoice z t (copyOn z t U) := by
  intro i
  by_cases h : U i
  · exact .inr (in_set h z t)
  exact .inl (out_set h z t)

lemma twinChoice.closed (m : Neighbours R) (k : twinChoice z t l)
    (e : edgeLegal (arcPorts R S) l) :
    keepsArcs R z t (fun i => l i = t i) := by
  intro i j a d
  rcases k j with h|h
  · exact False.elim (((arcPorts.proper m).mp e i j d.1) (a.trans (d.2.trans h.symm)))
  exact h

theorem twinChoice.breaks (m : Neighbours R) (k : twinChoice z t l)
    (e : edgeLegal (arcPorts R S) l) (b : soloPaint R z x y) (c : soloPaint R t u v) :
    ¬crossedAll R z t x y u v := by
  intro f
  have p : ∃ i, (i = x ∨ i = y) ∧ l i = t i := by
    rcases k x with g|g
    · rcases k y with h|h
      · exact False.elim ((arcPorts.proper m).mp e x y b.link
          (g.trans (b.equal.trans h.symm)))
      exact ⟨_,.inr rfl,h⟩
    exact ⟨_,.inl rfl,g⟩
  obtain ⟨i,a,d⟩ := p
  have H := k.closed m e
  have r : l u = t u := H.path d (f _ _ a (.inl rfl))
  have s : l v = t v := H.path d (f _ _ a (.inr rfl))
  exact (arcPorts.proper m).mp e u v c.link (r.trans (c.equal.trans s.symm))

end Frontier

end Xinghan.Plane
