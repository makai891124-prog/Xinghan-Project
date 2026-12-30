import IntegerDisk

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {u : I → V} {b : I → Bool} {A : V → V → Prop}
variable {f : V → Hue} {T : Tables V} {H E : Finset (V × V)}
variable [Fintype V]

def diskTypes (E : Finset (V × V)) (u : I → V) :=
  E.powerset.image (edgeDisk u)

def diskCoeff (E : Finset (V × V)) (u : I → V) (P : I → I → Prop) : ℤ :=
  ∑ H ∈ E.powerset with edgeDisk u H = P, diskWeight u H

omit [LinearOrder I] in
lemma group_edge_terms (E : Finset (V × V)) (u : I → V)
    (C : (I → I → Prop) → Prop) :
    (∑ H ∈ E.powerset, if C (edgeDisk u H) then diskWeight u H else 0) =
    ∑ Q ∈ diskTypes E u, if C Q then diskCoeff E u Q else 0 := by
  have mem : ∀ H ∈ E.powerset, edgeDisk u H ∈ diskTypes E u :=
    fun _ h => Finset.mem_image_of_mem _ h
  rw [← Finset.sum_fiberwise_of_maps_to mem]
  apply Finset.sum_congr rfl
  intro Q _
  unfold diskCoeff
  by_cases t : C Q
  · rw [ite_eq_left t]
    apply Finset.sum_congr rfl
    intro H h
    rw [(Finset.mem_filter.mp h).2,ite_eq_left t]
  · rw [ite_eq_right t]
    apply Finset.sum_eq_zero
    intro H h
    rw [(Finset.mem_filter.mp h).2,ite_eq_right t]

omit [LinearOrder I] in
lemma fixed_expansion (E : Finset (V × V)) (u : I → V) (b : I → Bool) :
    bandCount u b (validRows E) =
    ∑ Q ∈ diskTypes E u, if firstFixed Q b then diskCoeff E u Q else 0 := by
  rw [← group_edge_terms E u (fun Q => firstFixed Q b),bandCount,←Finset.sum_boole,
    weighted_inclusion]
  apply Finset.sum_congr rfl
  intro H _
  rw [Finset.sum_boole,←bandCount,band_formula (equal_flat H),diskWeight,edgeDisk,
    mul_ite,mul_zero]

theorem moment_expansion (E : Finset (V × V)) (u : I → V) (P : I → I → Prop) :
    diskMoment P u (validRows E) =
    ∑ Q ∈ diskTypes E u, if Resonates P Q then diskCoeff E u Q else 0 := by
  rw [← group_edge_terms E u (Resonates P),diskMoment,weighted_inclusion]
  apply Finset.sum_congr rfl
  intro H _
  rw [← diskMoment,disk_formula (equal_flat H),diskWeight,edgeDisk,mul_ite,mul_zero]

omit [LinearOrder I] in
lemma coefficient_exists (u : I → V) (h : (validRows E).Nonempty) :
    ∃ Q ∈ diskTypes E u, diskCoeff E u Q ≠ 0 := by
  obtain ⟨f,t⟩ := h
  let b := fun i => (f (u i)).1
  have p : (validRows E |>.filter (onBand u b)).Nonempty :=
    ⟨f,Finset.mem_filter.mpr ⟨t,fun _ => rfl⟩⟩
  have s : bandCount u b (validRows E) ≠ 0 := by
    unfold bandCount
    exact_mod_cast Finset.card_ne_zero.mpr p
  rw [fixed_expansion] at s
  obtain ⟨Q,m,k⟩ := Finset.exists_ne_zero_of_sum_ne_zero s
  exact ⟨Q,m,fun n => k (by rw [n,ite_self])⟩

end Xinghan.Plane
