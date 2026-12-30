import MixTracePair

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U W Z : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {a b c d e : I} {p : I → D}

open Pairing


open Fin.CommRing
variable {f g l r : D → Bit}


lemma Segment.port (m : Wide h p u) (t : Segment h U p u v W a b) (i : I) :
    delta u (piece G W u v) (p i) = pairBit a b i := by
  unfold delta bval
  rw [t.out_value m,m.all]
  have n := t.ends
  by_cases e : i = a
  · simp [e,pairBit,here,n]
  by_cases z : i = b
  · simp [z,pairBit,here,n.symm]
  simp [e,z,pairBit,here,double]

lemma Segment.even_local (m : Wide h p u) (t : Segment h U p u v W a b) :
    EvenAt G (delta u (piece G W u v)) :=
  delta_regular m.legal.1.regular_all (m.legal.1.regular_all.pieces t.legal.1.regular_all W)

lemma Segment.rev_local (m : Wide h p u) (t : Segment h U p u v W a b)
    (x : D) (i : site G x ∈ U) (j : site G (G.edge x) ∈ U) :
    delta u (piece G W u v) (G.edge x) = delta u (piece G W u v) x := by
  have d : u (G.edge x) = u x := m.legal.1.symm x
  simp only [delta,bval,d,t.local_eq m i j]

theorem Segment.lift (hp : G.Planar) (q : Bank G U p) (m : Wide h p u)
    (n : ∀ i, ∃ w, Narrow h p w i) (t : Segment h U p u v W a b) :
    ∃ f, TracePair G p f a b ∧
      ∀ x, site G x ∈ U → signal G f x = delta u (piece G W u v) x := by
  obtain ⟨u₁,q₁⟩ := n a
  obtain ⟨u₂,q₂⟩ := n b
  let l := delta u (piece G W u v)
  let r := delta u₁ u₂
  have d (i : I) : l (p i) = r (G.edge (p i)) := by
    rw [show r (G.edge (p i)) = r (p i) from delta_rev q₁.legal.1 q₂.legal.1 _]
    rw [show l (p i) = pairBit a b i from t.port m i]
    simp only [r,delta,narrow_bit q₁,narrow_bit q₂,pairBit]
  have j := compatible q (t.rev_local m) (fun x _ _ =>
    delta_rev q₁.legal.1 q₂.legal.1 x) d h.plain
  obtain ⟨f,k,g⟩ := integrate_bits h hp j
    (even_patch (t.even_local m) (delta_turn q₁.legal.1 q₂.legal.1) U)
  refine ⟨f,⟨k,?_⟩,?_⟩
  · intro i
    rw [g,ite_eq_left (show site G (p i) ∈ U from (q.leaves i).1)]
    exact t.port m i
  intro x z
  rw [g,ite_eq_left z]

end Marginal

end Xinghan.Plane
