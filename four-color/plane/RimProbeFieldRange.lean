import RimProbeFieldRead

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {m : V → ℕ}

variable [Fintype V] {p : Fin 5 → V} {Q : (V → Hue) → K}
variable {T : Finset Hue} {v u : V} {M : ℕ}


theorem SwapFamily.signal_range (h : SwapFamily E A) (b : Hue ≃ K)
    (w : ∀ f ∈ A, rimCycleOK (f ∘ p)) (k : E.card + 8 = 3 * Fintype.card V) :
    (∃ f ∈ A, canClose p f) ↔
      ∃ m, openSignal E A m b p ≠ 0 ∧ 6 ≤ (∑ v, m v) ∧
        dotBudget (∑ v, m v) ≤ A.card ∧ ∀ v, m v ≤ 3 := by
  constructor
  · intro s
    obtain ⟨r,n,d,t⟩ := (h.signal_iff b w).mp s
    have v : (closable A p).card ≤ A.card := Finset.card_filter_le _ _
    refine ⟨r,n,?_,d.trans v,t⟩
    by_contra! u
    exact n (h.five_silent b p k (by omega))
  rintro ⟨r,n,_⟩
  by_contra s
  apply n
  apply Finset.sum_eq_zero
  intro f j
  have v : fivePairs (b ∘ f ∘ p) = 0 :=
    by_contra fun z => s ⟨f,j,((w f j).opens b).mp z⟩
  rw [v,mul_zero]

theorem SwapFamily.open_count (h : SwapFamily E A) (b : Hue ≃ K)
    (w : ∀ f ∈ A, rimCycleOK (f ∘ p)) (k : E.card + 8 = 3 * Fintype.card V)
    (y : ∃ f ∈ A, canClose p f) : 16 ≤ (closable A p).card := by
  obtain ⟨r,n,d,t⟩ := (h.signal_iff b w).mp y
  have v : 6 ≤ (∑ i, r i) := by
    by_contra! u
    exact n (h.five_silent b p k (by omega))
  exact (dotBudget.mono v).trans d
end Frontier

end Xinghan.Plane
