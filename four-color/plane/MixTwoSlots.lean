import MixSlots

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U W Z : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {a b c d e : I} {p : I → D}

open Pairing


variable [Fintype I] {n : I → D → ℚ}


lemma exactly_two (r : Bank G U p) (m : Wide h p u) (n : Narrow h p v e)
    (j : Shut (net h) u v U W)
    (i : site G (p a) ∈ W) (d : a ≠ e) (z : cut (net h) u W + cut (net h) v W ≤ 2) :
    (slots G p W).card = 2 ∧ site G (p e) ∉ W := by
  obtain ⟨k,g⟩ := total_even (W:=W) m.legal.1 n.legal.1
  rw [wide_slots r m j,narrow_slots r n j] at z g
  have ma : a ∈ slots G p W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,i⟩
  by_cases b : site G (p e) ∈ W
  · have t : ({a,e} : Finset I) ⊆ slots G p W := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨ma,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩⟩
    have f : 2 ≤ (slots G p W).card := by simpa [d] using Finset.card_le_card t
    have f' : (2:ℚ) ≤ (slots G p W).card := by exact_mod_cast f
    rw [ite_eq_left b] at z
    linarith
  rw [ite_eq_right b,add_zero] at z g
  have f : 0 < (slots G p W).card := Finset.card_pos.mpr ⟨a,ma⟩
  have z' : (slots G p W).card ≤ 2 := by exact_mod_cast z
  have g' : (slots G p W).card = 2*k := by exact_mod_cast g
  exact ⟨by omega,b⟩

theorem find_pair (r : Bank G U p) (m : Wide h p u) (n : Narrow h p v e)
    (d : a ≠ e) : ∃ (b : I) (W : Set (Site G)), b ≠ a ∧ b ≠ e ∧
      Shut (net h) u v U W ∧ ∀ i, site G (p i) ∈ W ↔ i = a ∨ i = b := by
  obtain ⟨W,j,t,z⟩ := enclose m.legal.1 n.legal.1 (show site G (p a) ∈ U from (r.leaves a).1)
  obtain ⟨s,q⟩ := exactly_two r m n t j d z
  have a' : a ∈ slots G p W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,j⟩
  obtain ⟨b,m',f⟩ := Finset.exists_mem_ne (by omega : 1 < (slots G p W).card) a
  have h : ({a,b} : Finset I) = slots G p W := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset_iff.mpr ⟨a',Finset.singleton_subset_iff.mpr m'⟩
    simp [s,f.symm]
  refine ⟨b,W,f,fun e => q (e ▸ (Finset.mem_filter.mp m').2),t,?_⟩
  intro i
  have e := congrArg (fun X : Finset I => i ∈ X) h.symm
  simpa [slots] using Iff.of_eq e

end Marginal

end Xinghan.Plane
