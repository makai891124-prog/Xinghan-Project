import RimProbeWeaveSides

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

theorem closestSolo.clock_or_colour (m : Neighbours R) (s : CoversNames R S)
    (p : closestSolo R z t x y u v) (a : z x ≠ t u)
    (g : Injective σ) (h : noPass z t x u σ)
    (d : z i ≠ t i) (b : σ (z i) = t i) {l : ℕ} (r : Lap σ (z i) l) :
    CanUse R Quad ∨ ∃ k : ℕ, traceClock R z t σ i i (l*k+1) := by
  rcases layerLock.or_colour m s p.fst g with j|j
  · rcases layerLock.or_colour m s p.snd g with w|w
    · obtain ⟨n,c,f⟩ := p.period_locked m a g h j w d b
      obtain ⟨k,rfl⟩ := r.divides f
      exact .inr ⟨k,c⟩
    exact .inl w
  exact .inl j

lemma swap_lap {r s : Hue} (d : r ≠ s) : Lap (Equiv.swap r s) r 2 := by
  refine ⟨by omega,?_,?_⟩
  · rw [show (2:ℕ) = 1+1 by rfl,Function.iterate_succ_apply',
      Function.iterate_one,Equiv.swap_apply_left,Equiv.swap_apply_right]
  intro j h q
  by_contra k
  rw [show j = 1 by omega,Function.iterate_one,Equiv.swap_apply_left] at q
  exact d q.symm
end Frontier

end Xinghan.Plane
