import MixProject

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D V I J : Type} {x y : D} {i j : V} {S T : Set V}
variable {w u v : D → ℚ} {M N : D → Bool} {a b c : ℚ}

variable {L : Network D V}
variable [Fintype D]


lemma inside_mass (L : Network D V) (w : D → ℚ) {i : V} (e : i ∈ S) :
    mass (shrink L S) w (some ⟨i,e⟩) = mass L w i := by
  unfold mass
  simp only [shrink,proj_some]

lemma clip_mass (L : Network D V) (w : D → ℚ) {i : V} (e : i ∈ S) :
    mass L (clip L S w) i = mass L w i := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : L.src x = i
  · rw [clip_in (h.symm ▸ e : L.src x ∈ S)]
  simp [h]

lemma new_mass (r : ∀ x, (shrink L S).src x = (shrink L S).dst x → u x = 0) :
    mass (shrink L S) u none = cut L u Sᶜ := by
  unfold mass cut
  apply Finset.sum_congr rfl
  intro x _
  simp only [shrink,proj_none]
  by_cases h : L.src x ∈ S
  · simp [Network.out,h]
  by_cases k : L.dst x ∈ S
  · simp [Network.out,h,k]
  have z := r x (show project S (L.src x) = project S (L.dst x) by
    rw [proj_out h,proj_out k])
  simp [z]

lemma clip_cut (L : Network D V) (w : D → ℚ) (S : Set V) :
    cut L (clip L S w) Sᶜ = cut L w Sᶜ := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : L.out Sᶜ x
  · have k : L.dst x ∈ S := by simpa using h.2
    rw [clip_to k]
  simp [h]

lemma clip_load (p : UnitLoad L w) (e : cut L w S = 1) :
    UnitLoad (shrink L S) (clip L S w) := by
  refine ⟨?_,?_,clip_loop p.loop,?_⟩
  · intro x
    rw [clip]
    split
    · exact p.nn _
    exact le_rfl
  · intro x
    change clip L S w (L.rev x) = clip L S w x
    rw [clip,clip,p.symm,L.back]
    change (if L.dst x ∈ S ∨ L.src x ∈ S then _ else _) = _
    simp only [or_comm]
  rintro (_ | ⟨i,h⟩)
  · rw [new_mass (clip_loop p.loop),clip_cut,cut_compl p,e]
  rw [inside_mass _ _ h,clip_mass _ _ h,p.vertex]

end Marginal

end Xinghan.Plane
