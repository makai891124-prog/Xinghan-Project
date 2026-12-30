import RimProbeNameFactor

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


variable {s r : Fin 6} {t : Six}
variable {R L : V → V → Prop} {x v w y : V} {S K : Finset V} {f : V → Hue}

def sideAtOne (t : Six) : Prop := t 0 = t 2 ∧ t 0 ≠ t 1 ∧
  t 3 ≠ t 1 ∧ t 4 ≠ t 1 ∧ t 5 ≠ t 1

abbrev evenThree : Six := six q0 q1 q0 q2 q0 q3
abbrev innerPair : Six := six q0 q1 q0 q2 q3 q2

theorem side_patterns (v : Surjective t) (g : nearSix t) (a : sideAtOne t) :
    matchesByName t evenThree ∨ matchesByName t innerPair := by
  obtain ⟨e,d,b,c,l⟩ := a
  obtain ⟨_,_,z,m,n,p⟩ := g
  by_cases k : t 0 = t 4
  · exact .inl (saturates_names v (palette (t 0) (t 1) (t 3) (t 5)) _
      (six_ext rfl rfl e rfl k rfl))
  have w : FourNames (t 0) (t 1) (t 3) (t 4) :=
    ⟨d,by rw [e];exact z,k,b.symm,c.symm,m⟩
  have j := (((four_cover w (t 5)).resolve_left p).resolve_left l).resolve_right n.symm
  exact .inr (saturates_names v (palette (t 0) (t 1) (t 3) (t 4)) _
    (six_ext rfl rfl e rfl rfl j.symm))

lemma even_side (h : matchesByName t evenThree) : sideAtOne t ∧ t 0 = t 4 := by
  obtain ⟨σ,rfl⟩ := h
  exact ⟨⟨rfl,σ.injective.ne (show q0 ≠ q1 by decide),
    σ.injective.ne (show q2 ≠ q1 by decide),σ.injective.ne (show q0 ≠ q1 by decide),
    σ.injective.ne (show q3 ≠ q1 by decide)⟩,rfl⟩

lemma inner_side (h : matchesByName t innerPair) : sideAtOne t ∧ t 0 ≠ t 4 := by
  obtain ⟨σ,rfl⟩ := h
  exact ⟨⟨rfl,σ.injective.ne (show q0 ≠ q1 by decide),
    σ.injective.ne (show q2 ≠ q1 by decide),σ.injective.ne (show q3 ≠ q1 by decide),
    σ.injective.ne (show q2 ≠ q1 by decide)⟩,σ.injective.ne (show q0 ≠ q3 by decide)⟩

theorem count_side (v : Surjective t) (g : nearSix t) :
    (if sideAtOne t then (1:ℤ) else 0) =
      (if matchesByName t evenThree then 1 else 0) +
      (if matchesByName t innerPair then 1 else 0) := by
  by_cases q : sideAtOne t
  · rcases side_patterns v g q with h|h
    · have l : ¬ matchesByName t innerPair := fun r => (inner_side r).2 (even_side h).2
      simp [q,h,l]
    have l : ¬ matchesByName t evenThree := fun r => (inner_side h).2 (even_side r).2
    simp [q,h,l]
  have a : ¬ matchesByName t evenThree := fun m => q (even_side m).1
  have b : ¬ matchesByName t innerPair := fun m => q (inner_side m).1
  simp [q,a,b]

end Frontier

end Xinghan.Plane
