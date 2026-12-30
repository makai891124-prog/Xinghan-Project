import MixIdle

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U W Z : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {a b c d e : I} {p : I → D}

open Pairing


lemma idle_split (r : Bank G U p) (q : Wide h p u) (W : Set (Site G)) :
    idle h u W = idle h u (W ∩ U) + idle h u (W ∩ Uᶜ) := by
  rw [idle_sum,idle_sum,idle_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have ex (S : Set (Site G)) : exiting G S x ↔ site G x ∈ S ∧ site G (G.edge x) ∉ S := Iff.rfl
  by_cases a : site G x ∈ U
  · by_cases b : site G (G.edge x) ∈ U
    · simp [ex,a,b]
    simp [r.inlet q x ⟨a,b⟩]
  by_cases b : site G (G.edge x) ∈ U
  · have k : exiting G U (G.edge x) :=
      ⟨b,by rw [G.plain_eq h.plain]; exact a⟩
    have c : u x = 1 := (q.legal.1.symm x).symm.trans (r.inlet q _ k)
    simp [c]
  simp [ex,a,b]

theorem same_bank (r : Bank G U p) (q : Wide h p u) (o : Odd W.ncard)
    (t : cut (net h) third W = 1) : idle h u (W ∩ U) = 0 ∨ idle h u (W ∩ Uᶜ) = 0 := by
  have k : idle h u W = 2 := by
    rw [idle,q.legal.2 _ o t]
    rw [third_cut] at t
    linarith
  obtain ⟨i,a⟩ := idle_even q.legal.1 (W ∩ U)
  obtain ⟨j,b⟩ := idle_even q.legal.1 (W ∩ Uᶜ)
  rw [idle_split r q,a,b] at k
  have e : (i:ℚ) + j = 1 := by linarith
  have g : i+j = 1 := by exact_mod_cast e
  rcases show i = 0 ∨ j = 0 by omega with v|v
  · left
    simp [a,v]
  right
  simp [b,v]

end Marginal

end Xinghan.Plane
