import RimProbeWeaveDrop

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

theorem closestSolo.period_locked (m : Neighbours R) (p : closestSolo R z t x y u v)
    (a : z x ≠ t u) (g : Injective σ) (h : noPass z t x u σ)
    (r : layerLock R z x y σ) (s : layerLock R t u v σ)
    (d : z i ≠ t i) (b : σ (z i) = t i) :
    ∃ n : ℕ, traceClock R z t σ i i (n+1) ∧ σ^[n] (z i) = z i := by
  obtain ⟨n,k,l⟩ := sheetArc.read_walk h (sheetArc.drop_ties r s (p.cross_full m a g d b))
  change σ^[n] (z i) = t i at l
  cases n with
  | zero => exact False.elim (d l)
  | succ n =>
    rw [Function.iterate_succ_apply'] at l
    exact ⟨n,k,g (l.trans b.symm)⟩

theorem Lap.divides {D : Type} {f : D → D} {c : D} {d k : ℕ}
    (h : Lap f c d) (q : f^[k] c = c) : d ∣ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases s : k = 0
    · rw [s]; exact dvd_zero _
    have y := h.first k (Nat.pos_of_ne_zero s) q
    have z := h.pos
    have r : f^[k-d] c = c := by
      calc
        _ = f^[k-d] (f^[d] c) := by rw [h.closes]
        _ = c := by rw [←Function.iterate_add_apply,Nat.sub_add_cancel y,q]
    have e := dvd_add (ih _ (by omega) r) (dvd_refl d)
    rwa [Nat.sub_add_cancel y] at e
end Frontier

end Xinghan.Plane
