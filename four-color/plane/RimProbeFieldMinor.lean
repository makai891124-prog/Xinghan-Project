import RimProbeFieldPanel
import Mathlib.Tactic.Ring

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K]
variable {i j k : Hue} {f g : V → Hue} {r : K} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {W : V → Hue → K} {p : (V → Hue) → K}


def huePairs : Finset (Hue × Hue) :=
  {(q0,q1),(q0,q2),(q0,q3),(q1,q2),(q1,q3),(q2,q3)}

def hueDiff (z : Hue → K) (e : Hue × Hue) := z e.1 - z e.2

def hueDelta (z : Hue → K) := ∏ e ∈ huePairs, hueDiff z e

def hueMinor (z : Hue → K) (a : Hue) :=
  (if a.2 then (-1:K) else 1) *
    ∏ e ∈ huePairs.filter (fun e => e.1 ≠ a ∧ e.2 ≠ a), hueDiff z e

lemma huePairs.ne (e : (i,j) ∈ huePairs) : i ≠ j :=
  (by unfold huePairs q0 q1 q2 q3; decide :
    ∀ i j, (i,j) ∈ huePairs → i ≠ j) i j e

lemma huePairs.size : huePairs.card = 6 := by decide

lemma hueMinor.away (e : (i,j) ∈ huePairs) (g : k ≠ i) (h : k ≠ j) (z : Hue → K) :
    z i - z j ∣ hueMinor z k := by
  apply dvd_mul_of_dvd_right
  exact Finset.dvd_prod_of_mem (hueDiff z) (Finset.mem_filter.mpr ⟨e,g.symm,h.symm⟩)

lemma hueMinor.total (z : Hue → K) : (∑ c, hueMinor z c) = 0 := by
  have u : (Finset.univ : Finset Hue) = {q0,q1,q2,q3} := by decide
  rw [u]
  simp [hueMinor,hueDiff,Finset.prod_filter,huePairs,q0,q1,q2,q3]
  ring

lemma hueMinor.splits (e : (i,j) ∈ huePairs) (z : Hue → K) :
    splitsAt (z i - z j) i j (hueMinor z) := by
  refine ⟨?_,fun _ g h => hueMinor.away e g h z⟩
  have j₀ : j ∈ (Finset.univ : Finset Hue).erase i :=
    Finset.mem_erase.mpr ⟨(huePairs.ne e).symm,Finset.mem_univ _⟩
  have t := hueMinor.total z
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ←Finset.add_sum_erase _ _ j₀,←add_assoc] at t
  rw [eq_neg_of_add_eq_zero_left t]
  apply dvd_neg.mpr
  apply Finset.dvd_sum
  intro k a
  have m := Finset.mem_erase.mp a
  exact hueMinor.away e (Finset.mem_erase.mp m.2).1 m.1 z
end Frontier

end Xinghan.Plane
