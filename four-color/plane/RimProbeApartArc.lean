import RimProbeApartCover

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

variable {d₁ d₂ : S → Hue} {W : S → Prop} {F H B : Finset S}

variable {T : Prop} {P : S ⊕ S → Prop} {p₀ p₁ : S ⊕ S}

theorem freeBound.period (w : freeBound R z t σ) (g : Injective σ)
    (d : z i ≠ t i) (a : σ (z i) = t i) {l : ℕ} (r : Lap σ (z i) l) :
    ∃ k : ℕ, traceClock R z t σ i i (l*k+1) := by
  obtain ⟨n,b,c⟩ := freeArc.clock (w.cross d a)
  change σ^[n] (z i) = t i at c
  cases n with
  | zero => exact False.elim (d c)
  | succ n =>
    rw [Function.iterate_succ_apply'] at c
    obtain ⟨k,rfl⟩ := r.divides (g (c.trans a.symm))
    exact ⟨k,b⟩

/-- For every disagreement and every permutation sending its top
    read to its bottom read. No condition on either marked colour. -/
theorem edgeBest.all_periods (m : Neighbours R) (s : CoversNames R S)
    (p : edgeBest R z t x y u v) (g : Injective σ)
    (d : z i ≠ t i) (a : σ (z i) = t i) {l : ℕ} (r : Lap σ (z i) l) :
    CanUse R Quad ∨ ∃ k : ℕ, traceClock R z t σ i i (l*k+1) :=
  (p.discount m s g).imp_right fun w => w.period g d a r

theorem edgeBest.odd (m : Neighbours R) (s : CoversNames R S)
    (p : edgeBest R z t x y u v) (d : z i ≠ t i) :
    CanUse R Quad ∨ ∃ k : ℕ, traceClock R z t (Equiv.swap (z i) (t i)) i i (2*k+1) :=
  p.all_periods m s (Equiv.swap _ _).injective d (Equiv.swap_apply_left _ _) (swap_lap d)
end Frontier

end Xinghan.Plane
