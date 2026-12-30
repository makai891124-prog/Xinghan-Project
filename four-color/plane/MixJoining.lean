import MixRegular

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


omit [Fintype I] in
lemma joining (q : Bank G U p) (m : Wide h p u) (s : Segment h U p u v W a b)
    (t : Segment h Uᶜ (G.edge ∘ p) u w Z a b) :
    Admissible h (piece G U (piece G Z u w) (piece G W u v)) := by
  let l := piece G W u v
  let r := piece G Z u w
  have f : regular h l := m.legal.1.regular_all.pieces s.legal.1.regular_all W
  have g : regular h r := m.legal.1.regular_all.pieces t.legal.1.regular_all Z
  have j (i) : l (p i) = r (G.edge (p i)) :=
    (s.out_value m i).trans (t.out_value m.rev i).symm
  have k := (g.pieces f U).whole (compatible q (fun _ => s.local_eq m)
    (fun _ => t.local_eq m.rev) j h.plain)
  refine preserve q m s.legal t.legal k ?_ ?_
  · intro x d
    rw [piece,ite_eq_left d]
    unfold piece
    split
    · exact Or.inr rfl
    exact Or.inl rfl
  intro x d
  rw [piece,ite_eq_right d]
  unfold piece
  split
  · exact Or.inr rfl
  exact Or.inl rfl

omit [Fintype D] in
lemma two_out (t : Fintype.card I = 5) (d : a ≠ b) :
    (∑ i, if i = a ∨ i = b then (0:ℚ) else 1) = 3 := by
  have k (i : I) :
      (if i = a ∨ i = b then (0:ℚ) else 1) =
        1 - (if i = a then (1:ℚ) else 0) - (if i = b then (1:ℚ) else 0) := by
    by_cases q : i = a
    · simp [q,d]
    by_cases r : i = b <;> simp [q,r,d.symm]
  simp only [k,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,t]
  norm_num

theorem common_middle (q : Bank G U p) (m : Wide h p u) (k : Fintype.card I = 5)
    (s : attainable h U p u a b) (t : attainable h Uᶜ (G.edge ∘ p) u a b) :
    ∃ z, Admissible h z ∧ cut (net h) z U = 3 := by
  obtain ⟨v,W,r⟩ := s
  obtain ⟨w,Z,l⟩ := t
  refine ⟨_,joining q m r l,?_⟩
  rw [q.tally,←two_out k r.ends]
  apply Finset.sum_congr rfl
  intro i _
  rw [piece,ite_eq_left (show site G (p i) ∈ U from (q.leaves i).1),r.out_value m]

end Marginal

end Xinghan.Plane
