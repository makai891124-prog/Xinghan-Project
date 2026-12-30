import MixSideTrace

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


def Realizes (G : Hypermap D) (U W : Set (Site G)) (u v : D → ℚ) (f : D → Bit) :=
  ∀ x, site G x ∈ U → signal G f x = delta u (piece G W u v) x

omit [Fintype D] in
lemma Realizes.off (a : Realizes G U W u v f) (j : site G x ∈ U)
    (z : site G x ∉ W) : signal G f x = 0 := by
  rw [a x j,delta]
  simp only [bval,piece,z,ite_false,double]

lemma Realizes.inside (a : Realizes G U W u v f)
    (s : Segment h U p u v W c d) (j : site G x ∈ W)
    (z : site G (G.edge x) ∈ U) (r : site G (G.edge x) ∉ W) :
    signal G f x = 0 := by
  have eq := s.shut.2 x j z r
  rw [a x (s.shut.1 j),delta]
  simp only [bval,piece,j,ite_true,eq.1,eq.2,double]

lemma flux_restrict (a : Realizes G U W u v f) (b : Realizes G U Z u v g)
    (s : Segment h U p u v Z c d) (q : Disjoint W Z) (x : D) :
    (if exiting G Z x then signal G (fun y => f y * g y) x else 0) =
      if exiting G U x then f x * signal G g x else 0 := by
  by_cases z : site G x ∈ Z
  · have j := s.shut.1 z
    rw [product_rule,a.off j (Set.disjoint_left.mp q.symm z),mul_zero,add_zero]
    by_cases k : site G (G.edge x) ∈ U
    · rw [ite_eq_right (show ¬exiting G U x from fun e => e.2 k)]
      split
      next e => rw [b.inside s z k e.2,mul_zero]
      rfl
    rw [ite_eq_left (show exiting G Z x from ⟨z,fun e => k (s.shut.1 e)⟩),
      ite_eq_left (show exiting G U x from ⟨j,k⟩)]
  rw [ite_eq_right (show ¬exiting G Z x from fun e => z e.1)]
  split
  next e => rw [b.off e.1 z,mul_zero]
  rfl

theorem separated [Fintype I] (hp : G.Plain) (q : Bank G U p)
    (l : TracePair G p f a b) (r : TracePair G p g c d)
    (u1 : Realizes G U W u v f) (u2 : Realizes G U Z u v g)
    (s : Segment h U p u v Z c d) (n : Disjoint W Z) :
    f (p c) = f (p d) := by
  have k := (l.face.product r.face).flux hp Z
  rw [Finset.sum_congr rfl (fun x _ => flux_restrict u1 u2 s n x),
    ←q.reindex (fun x => f x * signal G g x)] at k
  simp only [r.ports] at k
  rw [sum_pairbit c d (fun i => f (p i))] at k
  exact (bit_zero _ _).mp k

end Marginal

end Xinghan.Plane
