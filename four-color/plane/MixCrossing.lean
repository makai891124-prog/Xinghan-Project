import MixFlux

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


def pairBit (a b i : I) : Bit := here a i + here b i

structure TracePair (G : Hypermap D) (p : I → D) (f : D → Bit) (a b : I) : Prop where
  face : constantFace G f
  ports : ∀ i, signal G f (p i) = pairBit a b i

variable [Fintype I]

omit [Fintype D] in
lemma sum_pairbit (a b : I) (w : I → Bit) : (∑ i, w i * pairBit a b i) = w a + w b := by
  simp [pairBit,here,mul_add,Finset.sum_add_distrib]

omit [Fintype D] [Fintype I] in
lemma bit_zero (x y : Bit) : x + y = 0 ↔ x = y := by
  refine ⟨fun k => add_right_cancel (k.trans (double y).symm),?_⟩
  rintro rfl
  exact double _

omit [Fintype D] [Fintype I] in
lemma product_rule (G : Hypermap D) (f g : D → Bit) (x : D) :
    signal G (fun y => f y * g y) x =
      f x * signal G g x + g (G.edge x) * signal G f x := by
  simp only [signal,mul_add]
  rw [mul_comm (g (G.edge x)) (f x),mul_comm (g (G.edge x)) (f (G.edge x)),
    ← add_assoc,add_assoc (f x * g x),double,add_zero]

theorem crossing (h : G.Plain) (t : Bank G U p)
    (m : TracePair G p f a b) (n : TracePair G p g c d) :
    f (p c) + f (p d) = g (G.edge (p a)) + g (G.edge (p b)) := by
  have z := (m.face.product n.face).flux h U
  rw [← t.reindex] at z
  simp only [product_rule,m.ports,n.ports,Finset.sum_add_distrib] at z
  rw [sum_pairbit c d (fun i => f (p i)),sum_pairbit a b (fun i => g (G.edge (p i)))] at z
  exact (bit_zero _ _).mp z

theorem independent (h : G.Plain) (t : Bank G U p)
    (m : TracePair G p f a b) (k : TracePair G p l a b) (n : TracePair G p g c d) :
    f (p c) + f (p d) = l (p c) + l (p d) :=
  (crossing h t m n).trans (crossing h t k n).symm

end Marginal

end Xinghan.Plane
