import RimProbeFieldSignal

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


def sampleSum (A : Finset (V → Hue)) (Q : (V → Hue) → K) (z : Hue → K) (m : V → ℕ) :=
  ∑ f ∈ A, spotReading m z f * Q f

def stripWeight (z : Hue → K) (v : V) (T : Finset Hue) (Q : (V → Hue) → K) (f : V → Hue) :=
  Q f * ∏ c ∈ T, (z (f v) - z c)

omit [IsDomain K] in
lemma sampleSum.strip (A : Finset (V → Hue)) (Q : (V → Hue) → K)
    (z : Hue → K) (m : V → ℕ) (v : V) (l : k ∉ T) :
    sampleSum A (stripWeight z v (insert k T) Q) z m =
    sampleSum A (stripWeight z v T Q) z (moreDots m v) -
    z k * sampleSum A (stripWeight z v T Q) z m := by
  unfold sampleSum
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro f _
  rw [spotReading.add]
  simp only [stripWeight,Finset.prod_insert l]
  ring

omit [IsDomain K] in
lemma sampleSum.raise (h : sampleSum A (stripWeight z v T Q) z m ≠ 0) :
    ∃ r : V → ℕ, sampleSum A Q z r ≠ 0 ∧ (∑ a, r a) ≤ (∑ a, m a) + T.card ∧
      (∀ a, a ≠ v → r a = m a) ∧ r v ≤ m v + T.card := by
  induction T using Finset.induction_on generalizing m with
  | empty =>
    have t : stripWeight z v ∅ Q = Q := by funext; simp [stripWeight]
    rw [t] at h
    exact ⟨m,h,by simp,fun _ _ => rfl,by simp⟩
  | @insert i D l ih =>
    rw [sampleSum.strip _ _ _ _ _ l] at h
    rw [Finset.card_insert_of_notMem l]
    by_cases j : sampleSum A (stripWeight z v D Q) z m = 0
    · rw [j,mul_zero,sub_zero] at h
      obtain ⟨r,a,b,c,d⟩ := ih h
      rw [moreDots.count] at b
      simp only [moreDots,ite_true] at d
      exact ⟨r,a,by omega,fun u e => (c _ e).trans (by simp [moreDots,e]),by omega⟩
    obtain ⟨r,a,b,c,d⟩ := ih j
    exact ⟨r,a,by omega,c,by omega⟩
end Frontier

end Xinghan.Plane
