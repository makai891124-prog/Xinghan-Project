import RimProbeGapDark

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

open Spin Canopy
variable {p : Fin 5 → V} {s r m : Fin 5} {Q : V → V → Prop}
variable {f g : V → Hue}

variable {a₀ b₀ : Fin 5 → Hue} {D : Fin 5 → Prop} {T : Tables V}
variable {p₁ p₂ : Fin 5 → V}

variable {z : Hue} {D : V → V → Prop}
variable {q : Fin 5 → V}

variable [Fintype V]

variable {S₂ : Finset V} {Q₂ : V → V → Prop}

variable {a₁ b₁ c₁ d₁ : V}

lemma ear_distinct (t : R v w) :
    ∀ f ∈ chordTable (withEdge R v d₁) (five_vals b₁ a₁ v d₁ c₁),
      f (five_vals b₁ a₁ v d₁ c₁ 2) ≠ f (five_vals b₁ a₁ w d₁ c₁ 2) := by
  intro f m
  exact (mem_chord.mp m).1 (.inl t)

/-- Fill one or the other of the two adjacent ears. Both five-site
    caps cannot violate the test. -/
theorem ear_trade (r : R a₁ v) (t : R v w) (s : R w d₁)
    (h : FiveCap (withEdge R v d₁) Q S x (five_vals b₁ a₁ v d₁ c₁))
    (k : FiveCap (withEdge R a₁ w) Q₂ S₂ y (five_vals b₁ a₁ w d₁ c₁)) :
    pentBlock (withEdge R v d₁) (five_vals b₁ a₁ v d₁ c₁) ≤
      3 * pentExit (withEdge R v d₁) (five_vals b₁ a₁ v d₁ c₁) ∨
    pentBlock (withEdge R a₁ w) (five_vals b₁ a₁ w d₁ c₁) ≤
      3 * pentExit (withEdge R a₁ w) (five_vals b₁ a₁ w d₁ c₁) := by
  rw [← h.no_empty_iff,← k.no_empty_iff]
  exact h.alternative k (ear_rows r s) (ear_distinct t)

theorem ear_double (r : R a₁ v) (t : R v w) (s : R w d₁)
    (h : FiveCap (withEdge R v d₁) Q S x (five_vals b₁ a₁ v d₁ c₁))
    (k : FiveCap (withEdge R a₁ w) Q₂ S₂ y (five_vals b₁ a₁ w d₁ c₁))
    (d : pentExit (withEdge R v d₁) (five_vals b₁ a₁ v d₁ c₁) = 0) :
    2 * pentLevel (withEdge R v d₁) (five_vals b₁ a₁ v d₁ c₁) 0 ≤
    pentExit (withEdge R a₁ w) (five_vals b₁ a₁ w d₁ c₁) := by
  have g := h.two_levels k (ear_rows r s) (ear_distinct t) d
  have q := pair_bound (withEdge R a₁ w) (five_vals b₁ a₁ w d₁ c₁) 2
  omega

end Frontier

end Xinghan.Plane
