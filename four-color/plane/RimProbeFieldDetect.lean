import RimProbeFieldScan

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


def liveTerms (A : Finset (V → Hue)) (Q : (V → Hue) → K) :=
  A.filter fun f => Q f ≠ 0

omit [IsDomain K] in
theorem sampleSum.live (A : Finset (V → Hue)) (Q : (V → Hue) → K) (z : Hue → K)
    (m : V → ℕ) :
    sampleSum (liveTerms A Q) Q z m = sampleSum A Q z m := by
  unfold sampleSum liveTerms
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro f u t
  have l : Q f = 0 := by
    by_contra d
    exact t (Finset.mem_filter.mpr ⟨u,d⟩)
  rw [l,mul_zero]

theorem sampleSum.witness (l : Injective z) (A : Finset (V → Hue)) (Q : (V → Hue) → K) :
    (∃ f ∈ A, Q f ≠ 0) ↔
      ∃ m, sampleSum A Q z m ≠ 0 ∧ dotBudget (∑ v, m v) ≤ (liveTerms A Q).card ∧
        ∀ v, m v ≤ 3 := by
  constructor
  · rintro ⟨f,u,t⟩
    have s : (liveTerms A Q).Nonempty := ⟨f,Finset.mem_filter.mpr ⟨u,t⟩⟩
    obtain ⟨m,d,k,w,_⟩ := sampleSum.detect l Q s fun _ h => (Finset.mem_filter.mp h).2
    rw [sampleSum.live] at d
    exact ⟨m,d,k,w⟩
  rintro ⟨m,u,_⟩
  by_contra! p
  exact u (Finset.sum_eq_zero fun f t => by rw [p _ t,mul_zero])

omit [Fintype V] in
lemma edgeReading.good (l : Injective z) (e : edgeLegal E f) :
    edgeReading E z f ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ u => sub_ne_zero.mpr (l.ne (e _ u))
end Frontier

end Xinghan.Plane
