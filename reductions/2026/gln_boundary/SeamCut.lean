import SeamCurrent

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

/-! The same orientation witness and the same high edges must serve
simultaneously for every vertex subset. Both signs use integer addition. -/
open Classical

variable {n m : ℕ}
namespace Side

def owner (s : Side n m) (i : Fin n ⊕ Fin m × Bool) : Fin s.vertices :=
  (s.incidence.symm i).1

def touches (s : Side n m) (U : Finset (Fin s.vertices)) (e : Fin m) (b : Bool) : Prop :=
  s.owner (.inr (e,b)) ∈ U

def signedSlot (s : Side n m) (t : Fin s.vertices → Phase) (U : Finset (Fin s.vertices))
    (i : Fin n ⊕ Fin m × Bool) : ℤ :=
  if s.owner i ∈ U then ((s.readHeight t i).val : ℤ) - 1 else 0

lemma slot_sum (s : Side n m) (t : Fin s.vertices → Phase) (U : Finset (Fin s.vertices)) :
    (∑ i, s.signedSlot t U i) = 0 := by
  rw [← Equiv.sum_comp s.incidence, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro v _
  simp only [signedSlot,owner,readHeight,s.incidence.symm_apply_apply]
  by_cases hv : v ∈ U
  · simp only [hv,↓reduceIte,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,← Nat.cast_sum]
    have he := phase_total (t v)
    rw [cost] at he
    rw [he]
    norm_num
  · simp [hv]

end Side

namespace Palette

def volume (s : Side n m) (a : Word m) (d : Word n) (t : Fin s.vertices → Phase)
    (U : Finset (Fin s.vertices)) : ℤ :=
  (∑ i : Fin n, if s.owner (.inl i) ∈ U then (1:ℤ) - (d i).val else 0) +
  ∑ e : Fin m, if s.touches U e true ∧ s.touches U e false then
      (if e ∈ high s a t then (3:ℤ) else 0) - (a e).val else 0

def flux (s : Side n m) (t : Fin s.vertices → Phase) (U : Finset (Fin s.vertices))
    (e : Fin m) : ℤ :=
  if s.touches U e true ∧ s.touches U e false then 0 else
    s.signedSlot t U (.inr (e,true)) + s.signedSlot t U (.inr (e,false))

def boundary (s : Side n m) (U : Finset (Fin s.vertices)) : Finset (Fin m) :=
  Finset.univ.filter fun e => ¬(s.touches U e true ↔ s.touches U e false)

theorem conservation {s : Side n m} {a : Word m} {d : Word n} {t : Fin s.vertices → Phase}
    (h : Compatible s a d t) (U : Finset (Fin s.vertices)) :
    volume s a d t U + ∑ e, flux s t U e = 0 := by
  rw [← s.slot_sum t U,volume, Fintype.sum_sum_type, Fintype.sum_prod_type,add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have he := h.1 i
    unfold Side.rim at he
    rw [Side.signedSlot]
    split <;> omega
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_bool,flux]
  by_cases he : s.touches U e true ∧ s.touches U e false
  · have ht := he.1
    have hf := he.2
    unfold Side.touches at ht hf
    rw [ite_eq_left he,ite_eq_left he,add_zero,Side.signedSlot,Side.signedSlot,
      ite_eq_left ht,ite_eq_left hf]
    have hw := h.2 e
    unfold Side.ends at hw
    by_cases hh : e ∈ high s a t
    · rw [ite_eq_left hh]
      have hm := (Finset.mem_filter.mp hh).2
      unfold Side.ends at hm
      omega
    rw [ite_eq_right hh]
    have hm := mt (fun hj => Finset.mem_filter.mpr
        (And.intro (Finset.mem_univ e) hj)) hh
    unfold Side.ends at hm
    omega
  rw [ite_eq_right he,ite_eq_right he,zero_add]

lemma flux_unit (s : Side n m) (t : Fin s.vertices → Phase)
    (U : Finset (Fin s.vertices)) (e : Fin m) :
    |flux s t U e| ≤ if e ∈ boundary s U then (1:ℤ) else 0 := by
  have ht : (s.readHeight t (.inr (e,true))).val < 3 := Fin.isLt _
  have hf : (s.readHeight t (.inr (e,false))).val < 3 := Fin.isLt _
  have hb : e ∈ boundary s U ↔ ¬(s.touches U e true ↔ s.touches U e false) := by
    rw [boundary, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
  simp only [hb]
  by_cases h : s.owner (.inr (e,true)) ∈ U <;>
    by_cases g : s.owner (.inr (e,false)) ∈ U <;>
    simp [flux,Side.signedSlot,Side.touches,h,g] <;> rw [abs_le] <;> constructor <;> omega

theorem cut_bound {s : Side n m} {a : Word m} {d : Word n} {t : Fin s.vertices → Phase}
    (h : Compatible s a d t) (U : Finset (Fin s.vertices)) :
    |volume s a d t U| ≤ ((boundary s U).card : ℤ) := by
  have he := eq_neg_of_add_eq_zero_left (conservation h U)
  rw [he,abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun e _ => flux_unit s t U e).trans ?_
  rw [← Finset.sum_filter]
  simp

variable {K : Type} [Field K] (p : Palette K)
theorem all_cuts (s : Side n m) (a : Word m) (d : Word n) (h : p.readSide s a d ≠ 0) :
    ∃ t, Compatible s a d t ∧ cost d + cost a = n + 3*(high s a t).card ∧
      ∀ U, volume s a d t U + ∑ e, flux s t U e = 0 ∧
        |volume s a d t U| ≤ ((boundary s U).card : ℤ) := by
  obtain ⟨t,ht,hb⟩ := p.witnessed_budget s a d h
  exact ⟨t,ht,hb,fun U => ⟨conservation ht U,cut_bound ht U⟩⟩

end Palette
end Xinghan.Boundary
