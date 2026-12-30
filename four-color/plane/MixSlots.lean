import MixEnclose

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


lemma bank_part (r : Bank G U p) (h : G.PlainCubic) (w : D → ℚ)
    (s : W ⊆ U) (q : ∀ x, site G x ∈ W → site G (G.edge x) ∈ U →
      site G (G.edge x) ∉ W → w x = 0) :
    cut (net h) w W = (∑ i, if site G (p i) ∈ W then w (p i) else 0) := by
  rw [r.reindex (fun x => if site G x ∈ W then w x else 0)]
  apply Finset.sum_congr rfl
  intro x _
  have k : (net h).out W x ↔ site G x ∈ W ∧ site G (G.edge x) ∉ W := Iff.rfl
  have j : exiting G U x ↔ site G x ∈ U ∧ site G (G.edge x) ∉ U := Iff.rfl
  by_cases b : site G x ∈ W
  · by_cases d : site G (G.edge x) ∈ U
    · by_cases z : site G (G.edge x) ∈ W
      · simp [k,j,z,d]
      simp [q x b d z]
    have z := mt (@s (site G (G.edge x))) d
    simp [k,j,s b,b,z,d]
  simp [k,b]

def slots (G : Hypermap D) (p : I → D) (W : Set (Site G)) :=
  Finset.univ.filter (fun i => site G (p i) ∈ W)

lemma wide_slots (r : Bank G U p) (q : Wide h p u) (k : Shut (net h) u v U W) :
    cut (net h) u W = ((slots G p W).card : ℚ) := by
  rw [bank_part r h u k.1 (fun x a b c => (k.2 x a b c).1)]
  simp only [q.all,Finset.sum_boole,slots]

lemma narrow_slots (r : Bank G U p) (q : Narrow h p v e) (k : Shut (net h) u v U W) :
    cut (net h) v W = if site G (p e) ∈ W then 1 else 0 := by
  rw [bank_part r h v k.1 (fun x a b c => (k.2 x a b c).2),
    Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
  · rw [q.at_a]
  intro i _ d
  simp [q.rest i d]

omit [Fintype I] in
lemma total_even (a : Integral (net h) u) (b : Integral (net h) v) :
    ∃ j : ℕ, cut (net h) u W + cut (net h) v W = 2 * (j:ℚ) := by
  obtain ⟨i,k⟩ := idle_even a W
  obtain ⟨j,l⟩ := idle_even b W
  unfold idle at k l
  have g : 0 ≤ cut (net h) u W + cut (net h) v W := by
    rw [cut,cut,←Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro x _
    split
    · exact add_nonneg (a.nn _) (b.nn _)
    exact le_of_eq (add_zero _).symm
  have v : (i:ℚ)+j ≤ (borderSize G W : ℚ) := by linarith only [g,k,l]
  have d : i+j ≤ borderSize G W := by exact_mod_cast v
  refine ⟨borderSize G W-(i+j),?_⟩
  rw [Nat.cast_sub d,Nat.cast_add]
  linarith only [k,l]

end Marginal

end Xinghan.Plane
