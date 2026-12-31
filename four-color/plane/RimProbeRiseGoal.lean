import RimProbeRiseTest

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

lemma edits.rename (z t : S → Hue) (g : Injective σ) :
    edits (σ ∘ z) (σ ∘ t) = edits z t := by
  ext i
  simp [edits.mem,g.eq_iff]

theorem closestSolo.other (p : closestSolo R z t x y u v) (a : z x ≠ t u)
    (q : soloPaint R l u v) (d : z x ≠ l u) :
    (edits z t).card ≤ (edits z l).card := by
  let e := Equiv.swap (l u) (t u)
  have b : (e ∘ z) x = z x := Equiv.swap_apply_of_ne_of_ne d a
  have c : (e ∘ l) u = t u := Equiv.swap_apply_left _ _
  have h := p.small _ _ (p.fst.rename e.injective) (q.rename e.injective) b c
  rwa [edits.rename _ _ e.injective] at h

theorem soloPaint.alternate (m : CriticalNet R S) (b : soloPaint R t u v)
    (c : soloPaint R l u v) (q : keepsArcs R t l U) :
    soloPaint R (copyOn t l U) u v ∧
    (copyOn t l U u = t u ∨ copyOn t l U u = l u) := by
  have h := CriticalNet.all_arcs m b c
  by_cases a : U u
  · exact ⟨copyOn.transfer m.simple b c q a h,.inr (copyOn.in_set a _ _)⟩
  have d : ¬ U v := fun r => a (q.path r (h v u (.inr rfl) (.inl rfl)))
  obtain ⟨k,s⟩ := b.join m.simple c q (fun t => False.elim (a t)) (fun t => False.elim (d t))
  exact ⟨k,.inl s⟩

end Frontier

end Xinghan.Plane
