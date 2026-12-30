import RimProbeGapCouple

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

lemma paint_with_edge :
    Kempe.Proper (withEdge R v w) f ↔ Kempe.Proper R f ∧ f v ≠ f w := by
  constructor
  · intro h
    exact ⟨fun _ _ e => h (.inl e),h (.inr (.inl ⟨rfl,rfl⟩))⟩
  rintro ⟨a,b⟩ _ _ (e|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact a e
  · exact b
  exact b.symm

variable [Fintype V] {a₁ b₁ c₁ d₁ : V}

/-- In the order b,a,v,w,d,c, fill a different ear on each side.
    Pin the common frame b=1, a=d=0, c=3. On that slice the two
    extra edges are automatic. -/
theorem ear_rows (r : R a₁ v) (s : R w d₁) :
    chordTable (withEdge R v d₁) (five_vals b₁ a₁ v d₁ c₁) =
    chordTable (withEdge R a₁ w) (five_vals b₁ a₁ w d₁ c₁) := by
  apply Finset.ext
  intro f
  rw [mem_chord,mem_chord,paint_with_edge,paint_with_edge]
  have t : pinEnds (five_vals b₁ a₁ v d₁ c₁) f = pinEnds (five_vals b₁ a₁ w d₁ c₁) f := rfl
  rw [t]
  have h (g : pinEnds (five_vals b₁ a₁ w d₁ c₁) f) :
      f a₁ = f d₁ := g.2.1.trans g.2.2.1.symm
  constructor
  · rintro ⟨⟨e,_⟩,g⟩
    exact ⟨⟨e,by rw [h g];exact (e s).symm⟩,g⟩
  rintro ⟨⟨e,_⟩,g⟩
  exact ⟨⟨e,by rw [← h g]; exact (e r).symm⟩,g⟩

end Frontier

end Xinghan.Plane
