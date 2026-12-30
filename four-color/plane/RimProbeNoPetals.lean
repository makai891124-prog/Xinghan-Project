import RimProbeShift

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}
variable {w₀ : Fin 10 → V}
variable {p : Fin 5 → V}
variable {r : Fin 10}

lemma even_spot_named (m : v ∈ evenSpots w₀) : ∃ i, v = w₀ (evenIdx i) := by
  simp only [evenSpots,Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩

variable [Fintype V]

lemma Petals.joints (z : CriticalNet R S) (h : Petals R x p w₀) :
    freeSpots R w₀ := by
  have near (i j : Fin 5) (e : evenIdx i + 2 = evenIdx j ∨ evenIdx i + 4 = evenIdx j) :
      ¬R (w₀ (evenIdx i)) (w₀ (evenIdx j)) := by
    rcases e with k|k
    · have d := (h.shift i).short_chord z (r:=2) (.inl rfl)
      rwa [outerShift,outerShift,add_zero,k] at d
    have d := (h.shift i).short_chord z (r:=4) (.inr rfl)
    rwa [outerShift,outerShift,add_zero,k] at d
  intro v a w b e
  obtain ⟨i,rfl⟩ := even_spot_named a
  obtain ⟨j,rfl⟩ := even_spot_named b
  have t : i ≠ j := fun k => z.simple.diff _ _ e (congrArg (w₀ ∘ evenIdx) k)
  have order : ∀ i j : Fin 5, i ≠ j →
      (evenIdx i + 2 = evenIdx j ∨ evenIdx i + 4 = evenIdx j) ∨
      (evenIdx j + 2 = evenIdx i ∨ evenIdx j + 4 = evenIdx i) := by decide
  exact (order _ _ t).elim (fun v => near i j v e) (fun v => near j i v (z.simple.back _ _ e))

/-- No hypothesis on exterior chords, paths, weights or initial colours. -/
theorem no_petals (z : CriticalNet R S) (h : Petals R x p w₀) : False :=
  no_free_petals z h (h.joints z)

end Frontier

end Xinghan.Plane
