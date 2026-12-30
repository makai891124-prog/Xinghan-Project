import RimProbePalette

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


def oneFlip (s : Six) (i j : Fin 6) : Hue :=
  if i = j then invert false (s j) else s j

theorem Patch.partner (h : Patch E u T) {f : V → Hue} (v : f ∈ T)
    {s : Six} (t : f ∘ u = s) (i : Fin 6) (x y : Hue) (g : gap (oneFlip s i) x y) :
    ∃ j, j ≠ i ∧ sameChain E (firstMap f) (u i) (u j) ∧ (s i).1 = (s j).1 := by
  by_contra no
  let R := sameChain E (firstMap f) (u i)
  have a (j : Fin 6) : R (u j) ↔ i = j := by
    constructor
    · intro c
      by_contra d
      apply no
      refine ⟨j,Ne.symm d,c,?_⟩
      rw [← t]
      exact chain_value (p:=firstMap f) c
    · rintro rfl
      exact connect_refl _
  have m : untilAt false R f ∈ T :=
    h.flex false _ v R (fun _ _ p q => connect_trans q p)
  apply h.shut _ m x y
  have b : (untilAt false R f) ∘ u = oneFlip s i := by
    funext j
    rw [← t]
    simp only [comp_apply,untilAt,oneFlip,a]
  rw [b]
  exact g

lemma Patch.trapped (h : Patch E u T) {f : V → Hue} (v : f ∈ T)
    (t : f ∘ u = (six q0 q2 q0 q3 q1 q2)) : False := by
  let R := fun i j => sameChain E (firstMap f) (u i) (u j)
  have z := h.disk (sameEdges E (firstMap f)) (Finset.filter_subset _ _)
  have sep (i j : Fin 6) (b : (((six q0 q2 q0 q3 q1 q2)) i).1 ≠ (((six q0 q2 q0 q3 q1 q2)) j).1) :
      ¬R i j := by
    intro g
    apply b
    rw [← t]
    exact chain_value (p:=firstMap f) g
  have a2 : R 2 0 ∨ R 2 4 := by
    obtain ⟨b,d,hb,cb⟩ := h.partner v t 2 q3 q0 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
    match b with
    | 0 => exact .inl hb
    | 1 => exact (by cases cb)
    | 2 => exact (d rfl).elim
    | 3 => exact (by cases cb)
    | 4 => exact .inr hb
    | 5 => exact (by cases cb)
  have a3 : R 3 1 ∨ R 3 5 := by
    obtain ⟨b,d,hb,cb⟩ := h.partner v t 3 q1 q3 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
    match b with
    | 0 => exact (by cases cb)
    | 1 => exact .inl hb
    | 2 => exact (by cases cb)
    | 3 => exact (d rfl).elim
    | 4 => exact (by cases cb)
    | 5 => exact .inr hb
  have a4 : R 4 0 ∨ R 4 2 := by
    obtain ⟨b,d,hb,cb⟩ := h.partner v t 4 q3 q1 ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
    match b with
    | 0 => exact .inl hb
    | 1 => exact (by cases cb)
    | 2 => exact .inr hb
    | 3 => exact (by cases cb)
    | 4 => exact (d rfl).elim
    | 5 => exact (by cases cb)
  rcases a3 with s|s
  · rcases a2 with a|a
    · exact sep 0 1 (by decide) (z.flat (by decide) (by decide) (by decide)
        (z.eqv.symm a) (z.eqv.symm s))
    · exact sep 1 2 (by decide) (z.flat (by decide) (by decide) (by decide) (z.eqv.symm s) a)
  · rcases a4 with a|a
    · exact sep 0 3 (by decide) (z.flat (by decide) (by decide) (by decide) (z.eqv.symm a) s)
    · exact sep 2 3 (by decide) (z.flat (by decide) (by decide) (by decide) (z.eqv.symm a) s)

theorem Patch.eliminate (h : Patch E u T) :
    weightAt u T (six q0 q1 q0 q2 q3 q1) = 0 := by
  rw [h.relabel (s:=(six q0 q2 q0 q3 q1 q2)) (perm6 q0 q2 q3 q1 (palette q0 q3 q1 q2) ⟨rfl,rfl,rfl,rfl⟩)
    (six_ext rfl rfl rfl rfl rfl rfl),weight_sum]
  apply Finset.sum_eq_zero
  intro f v
  exact ite_eq_right (h.trapped v)

end Frontier

end Xinghan.Plane
