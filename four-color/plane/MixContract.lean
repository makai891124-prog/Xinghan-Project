import MixNewMass

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D V I J : Type} {x y : D} {i j : V} {S T : Set V}
variable {w u v : D → ℚ} {M N : D → Bool} {a b c : ℚ}

variable {L : Network D V}
variable [Fintype D]


variable {R : Set (Option S)}

omit [Fintype D] in
lemma preimage_size (d : none ∉ R) : (project S ⁻¹' R).ncard = R.ncard := by
  have e : project S '' (project S ⁻¹' R) = R := by
    ext x
    refine ⟨?_,?_⟩
    · rintro ⟨i,h,rfl⟩
      exact h
    intro h
    cases x with
    | none => exact False.elim (d h)
    | some i =>
      have z : project S i.val = some i := proj_mem i.property
      exact ⟨i.val,show project S i.val ∈ R from z.symm ▸ h,z⟩
  have k : Set.InjOn (project S) (project S ⁻¹' R) := by
    intro i h j _ a
    apply proj_inj _ a
    by_contra b
    change project S i ∈ R at h
    rw [proj_out b] at h
    exact d h
  exact k.ncard_image.symm.trans (congrArg Set.ncard e)

lemma preimage_cut (L : Network D V) (w : D → ℚ) (d : none ∉ R) :
    cut (shrink L S) (clip L S w) R = cut L w (project S ⁻¹' R) := by
  apply Finset.sum_congr rfl
  intro x _
  have a : (shrink L S).out R x ↔ L.out (project S ⁻¹' R) x := Iff.rfl
  by_cases h : (shrink L S).out R x
  · rw [ite_eq_left h,ite_eq_left (a.mp h)]
    apply clip_in
    by_contra b
    have m : project S (L.src x) ∈ R := h.1
    rw [proj_out b] at m
    exact d m
  rw [ite_eq_right h,ite_eq_right (mt a.mpr h)]

variable [Fintype V]

lemma reduced (o : Proper S) : Fintype.card (Option S) < Fintype.card V := by
  rw [Fintype.card_option,Set.fintypeCard_eq_ncard]
  have k := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card] at k
  have m := o.2.2
  omega

theorem contract (p : Feasible L w) (o : Proper S) (e : cut L w S = 1) :
    Feasible (shrink L S) (clip L S w) := by
  have k := clip_load p.toUnitLoad e
  have b : Even (Fintype.card (Option S)) := by
    rw [Fintype.card_option,Set.fintypeCard_eq_ncard,Nat.even_iff]
    have a := Nat.odd_iff.mp o.1
    omega
  have a (T : Set (Option S)) (j : Odd T.ncard) (n : none ∉ T) :
      1 ≤ cut (shrink L S) (clip L S w) T := by
    rw [preimage_cut _ _ n]
    exact p.lower _ (by rw [preimage_size n];exact j)
  refine ⟨k,?_⟩
  intro T j
  by_cases t : none ∈ T
  · rw [←cut_compl k T]
    exact a _ (odd_other b j) (fun h => h t)
  exact a _ j t

end Marginal

end Xinghan.Plane
