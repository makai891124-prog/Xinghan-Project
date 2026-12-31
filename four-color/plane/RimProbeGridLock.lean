import RimProbeGridNode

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
variable {F : Finset S} {j₀ : S × S}

/-- Colours absent from the shared part act on all compatible records. -/
def unshared (z t : S → Hue) (r : Hue) : Prop :=
  ∀ i, z i = t i → z i ≠ r

lemma unshared.keep (d : unshared z t r) (g : unshared z t s) (q : respectsFixed z t l) :
    respectsFixed z t (Equiv.swap r s ∘ l) := by
  intro i h
  change z i = Equiv.swap r s (l i)
  rw [←q i h,Equiv.swap_apply_of_ne_of_ne (d i h) (g i h)]

theorem closestSolo.absent (p : closestSolo R z t x y x y) (m : fanFrame R S)
    (a : z x ≠ t x) (d : unshared z t (z x)) (g : unshared z t s) :
    s = z x ∨ s = t x := by
  have h := p.no_third m a (p.fst.rename (Equiv.swap (z x) s).injective)
    (d.keep g (fun _ _ => rfl))
  simpa only [Function.comp_apply,Equiv.swap_apply_left] using h

/-- Two unused colours exchanged at one changed vertex must also
    exchange the marks. This conclusion does not need the plane. -/
theorem closestSolo.force_swap (p : closestSolo R z t x y x y) (a : z x ≠ t x)
    (u : z i ≠ t i) (d : unshared z t (t i)) (g : unshared z t (z i)) :
    Equiv.swap (t i) (z i) (t x) = z x := by
  by_contra r
  have k := d.keep g (show respectsFixed z t t from fun _ h => h)
  exact u (p.block_at a (Equiv.swap (t i) (z i)).injective
    (fun j h => (k j h).symm.trans h) (Ne.symm r) (Equiv.swap_apply_left _ _))
end Frontier

end Xinghan.Plane
