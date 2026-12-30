import RimProbePentSpare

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

lemma only_spot (h : goodWord a₀) (b : spot a₀ s) (c : ¬spot a₀ (nxt s))
    (d : ¬spot a₀ (nxt (nxt (nxt (nxt s))))) :
    ∀ j, spot a₀ j ↔ j = s := by
  intro j
  refine ⟨fun u => ?_,fun e => e.symm ▸ b⟩
  rcases around_five s j with e|e|e|e|e
  · exact e
  · exact (c (e ▸ u)).elim
  · exact (spot_excludes h b (e ▸ u)).elim
  · rw [e] at u
    have a := spot_excludes h u
    rw [nxt_cycle] at a
    exact (a b).elim
  exact (d (e ▸ u)).elim

theorem pivot_rows (h : FiveBand L p) (v : ∀ s, freePivot L p s) :
    FiveCaps (twinTrace L p) (loneTrace L p) := by
  intro s
  obtain ⟨f,m,z⟩ := v s
  have a := h.good m
  have no : ∀ i : Fin 5, i ≠ nxt (nxt i) ∧ i ≠ nxt (nxt (nxt i)) := by decide
  have x : ¬spot (f ∘ p) (nxt (nxt s)) := by
    rw [spot,nxt_cycle]
    exact (z _ (no s).2).symm
  have y : ¬spot (f ∘ p) (nxt (nxt (nxt (nxt s)))) := by
    simp only [spot,nxt_cycle]
    exact z _ (no s).1
  by_cases b : spot (f ∘ p) s
  · by_cases c : spot (f ∘ p) (nxt s)
    · exact .inl ⟨_,m,next_spots a b c⟩
    exact .inr (.inl ⟨_,m,only_spot a b c y⟩)
  right;right
  by_cases c : spot (f ∘ p) (nxt s)
  · left
    exact ⟨_,m,only_spot a c x (by rw [nxt_cycle];exact b)⟩
  right
  have r : spot (f ∘ p) (nxt (nxt (nxt s))) := by
    obtain ⟨i,l⟩ := some_spot a
    rcases around_five s i with rfl|rfl|rfl|rfl|rfl
    · exact (b l).elim
    · exact (c l).elim
    · exact (x l).elim
    · exact l
    exact (y l).elim
  exact ⟨_,m,only_spot a r y (by simp only [nxt_cycle];exact x)⟩

end Frontier

end Xinghan.Plane
