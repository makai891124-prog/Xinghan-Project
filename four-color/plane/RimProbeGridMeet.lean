import RimProbeGridLift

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

/-- If both labels occur away from the marked row and column, a
    permutation that keeps all old agreements cannot reconcile the cell
    without matching the marked cell too. -/
theorem closestSolo.block_at (p : closestSolo R z t x y u v) (a : z x ≠ t u)
    (h : Injective σ) (f : ∀ i, z i = t i → σ (t i) = t i)
    (b : z x ≠ σ (t u)) (w : σ (t i) = z i) : z i = t i := by
  have d := p.other a (p.snd.rename h) b
  have e : edits z (σ ∘ t) ⊆ edits z t := by
    intro j g
    rw [edits.mem] at g ⊢
    intro c
    exact g (c.trans (f _ c).symm)
  have r : edits z (σ ∘ t) = edits z t := Finset.eq_of_subset_of_card_le e d
  by_contra n
  have y := edits.mem.mpr n
  rw [←r] at y
  exact edits.mem.mp y w.symm

theorem closestSolo.some_moved (p : closestSolo R z t x y u v) (a : z x ≠ t u)
    (h : Injective σ) (b : z x ≠ σ (t u))
    (k : z i ≠ t i) (w : σ (t i) = z i) :
    ∃ j, z j = t j ∧ σ (t j) ≠ t j := by
  by_contra! c
  exact k (p.block_at a h c b w)

end Frontier

end Xinghan.Plane
