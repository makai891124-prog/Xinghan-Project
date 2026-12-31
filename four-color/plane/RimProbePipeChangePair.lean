import RimProbePipeSigns

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

variable {u v : Site G}

def winsCut (G : Hypermap D) (s : Site G → Bool) (u v : Site G) :=
  (∀ U, 0 < cutDefect G (signLoad s) U → u ∈ U ∧ v ∉ U) ∧
  (∀ U, v ∈ U → u ∉ U → cutDefect G (signLoad s) U ≤ -4)

theorem turnPair.test (h : G.PlainCubic) (a : shortByOne G f (signLoad s) i j)
    (p : s u = true) (q : s v = false) :
    fitsCuts G (signLoad (turnPair s u v)) ↔ winsCut G s u v := by
  have t : (∑ k, signLoad (turnPair s u v) k) = 0 :=
    (turnPair.total p q).trans (a.total h)
  have w (U : Finset (Site G)) :
      wholeLoad (signLoad (turnPair s u v)) U ≤ unitBorder G U ↔
        cutDefect G (signLoad s) U + 4 * (insideMark U v - insideMark U u) ≤ 0 := by
    rw [←turnPair.defect p q,cutDefect,sub_nonpos]
  simp only [fitsCuts,t,true_and,w,winsCut]
  constructor
  · intro r
    constructor
    · intro U k
      have d := r U
      by_cases m : u ∈ U <;> by_cases n : v ∈ U <;> simp [insideMark,m,n] at d ⊢ <;> omega
    intro U n m
    have d := r U
    simp [insideMark,m,n] at d
    omega
  rintro ⟨r,l⟩ U
  have g := a.upper h U
  have k := r U
  have m := l U
  by_cases d : u ∈ U <;> by_cases e : v ∈ U <;>
    simp [insideMark,d,e] at k m ⊢ <;> omega

end Frontier

end Xinghan.Plane
