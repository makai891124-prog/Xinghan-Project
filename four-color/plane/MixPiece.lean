import MixTwin

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D I : Type} {G : Hypermap D} [Fintype D]
variable {x y : D} {U W Z : Set (Site G)} {u v w : D → ℚ} {h : G.PlainCubic}
variable {a b c d e : I} {p : I → D}

open Pairing


def piece (G : Hypermap D) (W : Set (Site G)) (u v : D → ℚ) (x : D) :=
  if site G x ∈ W then v x else u x

lemma Segment.local_eq (s : Segment h U p u v W a b) (m : Wide h p u)
    (j : site G x ∈ U) (k : site G (G.edge x) ∈ U) :
    piece G W u v (G.edge x) = piece G W u v x := by
  have d : u (G.edge x) = u x := m.legal.1.symm x
  have e : v (G.edge x) = v x := s.legal.1.symm x
  rw [piece,piece,d,e]
  by_cases t : site G x ∈ W
  · rw [ite_eq_left t]
    split
    · rfl
    next z =>
      have g := s.shut.2 x t k z
      exact g.1.trans g.2.symm
  rw [ite_eq_right t]
  split
  next z =>
    have f := s.shut.2 (G.edge x) z
    have eq : (net h).dst (G.edge x) = site G x := (net h).back x
    rw [eq] at f
    have n := f j t
    rw [e,d] at n
    exact n.2.trans n.1.symm
  rfl

lemma Segment.out_value (s : Segment h U p u v W a b) (m : Wide h p u) (i : I) :
    piece G W u v (p i) = if i = a ∨ i = b then 0 else 1 := by
  unfold piece
  have k := s.marks i
  unfold changes at k
  rw [m.all]
  by_cases z : site G (p i) ∈ W
  · rw [ite_eq_left z]
    split
    next d => exact (k.mpr d).2
    next n => exact (s.legal.1.binary _).resolve_left (fun y => n (k.mp ⟨z,y⟩))
  rw [ite_eq_right z,ite_eq_right (show ¬(i = a ∨ i = b) from fun q => z (k.mpr q).1)]

end Marginal

end Xinghan.Plane
