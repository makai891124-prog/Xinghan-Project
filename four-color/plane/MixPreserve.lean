import MixSide

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U W Z : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {a b c d e : I} {p : I → D}

open Pairing


variable {z : D → ℚ}

lemma tight_le_two (p : Integral (net h) z) (o : Odd W.ncard)
    (t : cut (net h) third W = 1) (l : cut (net h) z W ≤ 2) : cut (net h) z W = 1 := by
  obtain ⟨j,e⟩ := idle_even p W
  rw [idle] at e
  have g := p.feasible.lower W o
  rw [third_cut] at t
  have a : (0:ℚ) < (j:ℚ) := by linarith
  have b : 0 < j := by exact_mod_cast a
  have b : 1 ≤ j := b
  have d : (1:ℚ) ≤ (j:ℚ) := by exact_mod_cast b
  linarith

lemma one_source (q : Admissible h u) (g : Admissible h v)
    (p : Integral (net h) z) (o : Odd W.ncard)
    (t : cut (net h) third W = 1) (a : idle h u (W ∩ U) = 0)
    (d : ∀ x, site G x ∉ U → z x = u x ∨ z x = v x) :
    cut (net h) z W = 1 := by
  apply tight_le_two p o t
  calc
    _ ≤ cut (net h) u W + cut (net h) v W := by
      rw [cut,cut,cut,←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro x _
      by_cases b : (net h).out W x
      · rw [ite_eq_left b,ite_eq_left b,ite_eq_left b]
        by_cases i : site G x ∈ U
        · have l : exiting G (W ∩ U : Set (Site G)) x := ⟨⟨b.1,i⟩,fun j => b.2 j.1⟩
          rw [idle_zero q.1 a x l]
          rcases p.binary x with e|e <;> linarith only [g.1.nn x,e]
        rcases d x i with e|e <;> linarith only [q.1.nn x,g.1.nn x,e]
      rw [ite_eq_right b,ite_eq_right b,ite_eq_right b,add_zero]
    _ = 2 := by rw [q.2 _ o t,g.2 _ o t];norm_num

theorem preserve (r : Bank G U p) (q : Wide h p u)
    (g : Admissible h v) (f : Admissible h w) (j : Integral (net h) z)
    (l : ∀ x, site G x ∈ U → z x = u x ∨ z x = v x)
    (b : ∀ x, site G x ∉ U → z x = u x ∨ z x = w x) : Admissible h z := by
  refine ⟨j,?_⟩
  intro S o t
  rcases same_bank r q o t with a|a
  · exact one_source q.legal f j o t a b
  exact one_source q.legal g j o t a (fun x d => l x (not_not.mp d))

end Marginal

end Xinghan.Plane
