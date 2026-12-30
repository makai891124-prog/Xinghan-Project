import RimProbeUniversal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


lemma weight_nonneg (u : Fin 6 → V) (T : Tables V) (t : Six) :
    0 ≤ weightAt u T t := Int.natCast_nonneg _

lemma weight_positive {t : Six} :
    0 < weightAt u T t ↔ ∃ f ∈ T, f ∘ u = t := by
  rw [weightAt,Int.natCast_pos,Finset.card_pos]
  simp only [Finset.Nonempty,Finset.mem_filter]

lemma Patch.positive (h : Patch E u T) (a : T.Nonempty) : 0 < scale u T := by
  obtain ⟨f,m⟩ := a
  have k : 0 < weightAt u T (f ∘ u) := weight_positive.mpr ⟨f,m,rfl⟩
  rw [h.intersection (h.around _ m)] at k
  have b : 0 ≤ scale u T := weight_nonneg _ _ _
  by_contra q
  rw [le_antisymm (not_lt.mp q) b,mul_zero] at k
  exact lt_irrefl _ k

theorem Patch.support (h : Patch E u T) (a : T.Nonempty) {t : Six} (n : nearSix t) :
    (∃ f ∈ T, f ∘ u = t) ↔ 3 ≤ shared t := by
  rw [← weight_positive,h.intersection n]
  have b := h.positive a
  constructor
  · intro x
    by_contra e
    have s : (↑(shared t) : ℤ) - 2 ≤ 0 := by omega
    exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg s b.le)) x
  · intro g
    exact mul_pos (by omega) b

lemma Patch.all_shared (h : Patch E u T) {f : V → Hue} (m : f ∈ T) :
    3 ≤ shared (f ∘ u) :=
  (h.support ⟨f,m⟩ (h.around _ m)).mp ⟨f,m,rfl⟩

theorem Patch.characterize (h : Patch E u T) (a : T.Nonempty) (t : Six) :
    (∃ f ∈ T, f ∘ u = t) ↔ nearSix t ∧ 3 ≤ shared t := by
  constructor
  · rintro ⟨f,m,rfl⟩
    exact ⟨h.around _ m,h.all_shared m⟩
  · rintro ⟨n,b⟩
    exact (h.support a n).mpr b

end Frontier

end Xinghan.Plane
