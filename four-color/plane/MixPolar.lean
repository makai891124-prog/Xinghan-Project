import MixBank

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


def Polar (h : G.PlainCubic) (U : Set (Site G)) :=
  ∀ u, Admissible h u → cut (net h) u U = 1 ∨ cut (net h) u U = 5

structure Wide (h : G.PlainCubic) (p : I → D) (u : D → ℚ) : Prop where
  legal : Admissible h u
  all : ∀ i, u (p i) = 1

structure Narrow (h : G.PlainCubic) (p : I → D) (v : D → ℚ) (a : I) : Prop where
  legal : Admissible h v
  at_a : v (p a) = 1
  rest : ∀ i, i ≠ a → v (p i) = 0

omit [Fintype I] in
theorem avg_below {L : Type} [Fintype L] {q : L → ℚ} {A : L → D → ℚ}
    (m : Ensemble (net h) third L q A) (t : Polar h U) (k : borderSize G U = 5)
    {x : D} :
    ∃ i, Admissible h (A i) ∧ A i x = 1 ∧ cut (net h) (A i) U = 1 := by
  let f := fun i => cut (net h) (A i) U - 4 * A i x
  have j : (∑ i, q i * f i) < 1 := by
    simp only [f,mul_sub,Finset.sum_sub_distrib,mul_left_comm (q _) (4:ℚ),← Finset.mul_sum,
      m.mean,m.cut_mean,third_cut,k]
    norm_num [third]
  obtain ⟨i,z,l⟩ := m.below j
  have a : Admissible h (A i) := ⟨m.valid _ z,fun _ => m.tight_on z⟩
  unfold f at l
  refine ⟨i,a,?_⟩
  rcases t _ a with b|b <;> rcases a.1.binary x with e|e <;>
    first | exact ⟨e,b⟩ | linarith only [l,b,e]

theorem has_wide (hp : G.PlanarBridgeless) (r : Bank G U p)
    (k : borderSize G U = 5) (t : Polar h U) :
    ∃ u, Wide h p u := by
  obtain ⟨L,fl,q,A,m⟩ := thirds_on_plane h hp
  have e : (∑ i, q i * (-cut (net h) (A i) U)) < -1 := by
    simp only [mul_neg,Finset.sum_neg_distrib,m.cut_mean,third_cut,k]
    norm_num
  obtain ⟨i,z,l⟩ := m.below e
  have a : Admissible h (A i) := ⟨m.valid _ z,fun _ => m.tight_on z⟩
  have d := (t _ a).resolve_left (by linarith)
  refine ⟨_,a,?_⟩
  intro j
  have v (s : I) : A i (p s) ≤ 1 := by
    rcases a.1.binary (p s) with b|b <;> norm_num [b]
  by_contra n
  have w : (∑ s, A i (p s)) < ∑ _s : I, (1:ℚ) :=
    Finset.sum_lt_sum (fun s _ => v s) ⟨j,Finset.mem_univ _,lt_of_le_of_ne (v j) n⟩
  rw [←r.tally h,d,Finset.sum_const,Finset.card_univ,← r.count,k] at w
  norm_num at w

end Marginal

end Xinghan.Plane
