import Mathlib

namespace Xinghan.HoleCriterion
open Finset
set_option maxHeartbeats 1200000

abbrev Cell := Finset ℕ

def Paid (K : Finset Cell) (F : Cell → ℝ) : Prop :=
  ∃ g : Cell → Cell → ℝ, ∀ A, F A = ∑ D ∈ K, g D (A ∩ D)

theorem divisor_readout (K : Finset Cell) (w : Cell → ℝ) :
    Paid K (fun A => ∑ D ∈ K, if D ⊆ A then w D else 0) := by
  refine ⟨fun D S => if D = S then w D else 0,fun A => ?_⟩
  refine sum_congr rfl fun D _ => ?_
  have h : D = A ∩ D ↔ D ⊆ A :=
    ⟨fun e => e.symm ▸ inter_subset_left,fun e => (inter_eq_right.mpr e).symm⟩
  simp only [h]

theorem contrast (S B D : Cell) (f : Cell → ℝ) (h : ¬ B ⊆ D) :
    ∑ T ∈ B.powerset, (-1:ℝ)^T.card * f ((S ∪ T) ∩ D) = 0 := by
  obtain ⟨x,hx,hd⟩ := not_subset.mp h
  have he := sum_powerset_insert (notMem_erase x B)
    (fun T => (-1:ℝ)^T.card * f ((S ∪ T) ∩ D))
  rw [insert_erase hx] at he
  rw [he,← sum_add_distrib]
  refine sum_eq_zero fun T ht => ?_
  have hxt : x ∉ T := fun u => notMem_erase x B (mem_powerset.mp ht u)
  have e : (S ∪ insert x T) ∩ D = (S ∪ T) ∩ D := by
    ext y
    by_cases hy : y = x
    · simp [hy,hd]
    · simp [hy]
  rw [e,card_insert_of_notMem hxt,pow_succ]
  ring

theorem missing (K : Finset Cell) (down : ∀ D ∈ K, ∀ B : Cell, B ⊆ D → B ∈ K)
    (F : Cell → ℝ) (h : Paid K F) (S B : Cell) (bad : B ∉ K) :
    ∑ T ∈ B.powerset, (-1:ℝ)^T.card * F (S ∪ T) = 0 := by
  obtain ⟨g,hg⟩ := h
  simp_rw [hg,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun D hd => contrast S B D (g D) ?_
  exact fun u => bad (down D hd B u)

theorem maximal (U : Cell) (K : Finset Cell)
    (down : ∀ D ∈ K, ∀ B : Cell, B ⊆ D → B ∈ K)
    (F : Cell → ℝ) (h : Paid K F) (hz : F ∅ = 1) :
    ∃ S : Cell, S ⊆ U ∧ F S ≠ 0 ∧ U \ S ∈ K := by
  classical
  let J := U.powerset.filter (fun S => F S ≠ 0)
  have ne : J.Nonempty := ⟨∅, by simp [J,hz]⟩
  obtain ⟨S,hs,hm⟩ := exists_max_image J card ne
  obtain ⟨hu,hn⟩ := mem_filter.mp hs
  have su := mem_powerset.mp hu
  refine ⟨S,su,hn,?_⟩
  by_contra bad
  have zero := missing K down F h S (U \ S) bad
  rw [sum_eq_single_of_mem ∅ (by simp)] at zero
  · exact hn (by simpa using zero)
  · intro T ht ht0
    have tu := mem_powerset.mp ht
    have z : F (S ∪ T) = 0 := by
      by_contra p
      have ss : S ∪ T ⊆ U := union_subset su (tu.trans sdiff_subset)
      have sm := hm (S ∪ T) (mem_filter.mpr ⟨mem_powerset.mpr ss,p⟩)
      have eq := eq_of_subset_of_card_le (subset_union_left : S ⊆ S ∪ T) sm
      obtain ⟨t,ht'⟩ := nonempty_iff_ne_empty.mpr ht0
      exact (mem_sdiff.mp (tu ht')).2 (eq.symm ▸ mem_union_right S ht')
    rw [z,mul_zero]

theorem down_holes (U : Cell) (K : Finset Cell) (H : Cell → Prop)
    (down : ∀ D ∈ K, ∀ B : Cell, B ⊆ D → B ∈ K)
    (lower : ∀ S, H S → ∀ T, T ⊆ S → H T) :
    (∃ F, Paid K F ∧ F ∅ = 1 ∧ ∀ A, A ⊆ U → F A ≠ 0 → H A) ↔
      ∃ S, S ⊆ U ∧ H S ∧ U \ S ∈ K := by
  constructor
  · rintro ⟨F,p,hz,h⟩
    obtain ⟨S,su,ns,sk⟩ := maximal U K down F p hz
    exact ⟨S,su,h S su ns,sk⟩
  · rintro ⟨S,_,hs,hk⟩
    refine ⟨fun A => if A ∩ (U \ S) = ∅ then 1 else 0,?_,by simp,?_⟩
    · refine ⟨fun D X => if D = U \ S then (if X = ∅ then 1 else 0) else 0,fun A => ?_⟩
      simp [hk]
    · intro A au p
      apply lower S hs
      intro x hx
      by_contra z
      have a : A ∩ (U \ S) ≠ ∅ :=
        nonempty_iff_ne_empty.mp ⟨x,mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨au hx,z⟩⟩⟩
      simp [a] at p

end Xinghan.HoleCriterion
