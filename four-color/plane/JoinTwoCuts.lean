import JoinBoundary
import FiveFlow

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {D : Type} {G : Hypermap D}
variable {M H z s : D → Bool} {a : D → Color}


def Both (G : Hypermap D) (M : D → Bool) := ∀ x, M (G.edge x) = M x

structure Perfect (G : Hypermap D) (M : D → Bool) : Prop where
  both : Both G M
  one : ∀ x, oneOf (M x) (M (G.node x)) (M (G.node (G.node x)))

def putFace (G : Hypermap D) (M : D → Bool) : Moves G Bool where
  e := onArc M
  n x := onArc M (G.node x)
  f _ b := b
  triangle x b := by
    change ((b ^^ (! M x)) ^^ (! M (G.node (G.face (G.edge x))))) = b
    rw [G.edgeK]
    cases M x <;> cases b <;> rfl

def putNode (b : Both G H) : Moves G Bool where
  e := onArc H
  n _ t := t
  f := onArc H
  triangle x t := by
    change ((t ^^ (! H x)) ^^ (! H (G.edge x))) = t
    rw [b]
    cases t <;> cases H x <;> rfl

lemma twice {G : Hypermap D} [Fintype D] (h : G.Plain) (b : Both G M) :
    Returns G.edge (onArc M) := by
  apply return_two (fun x => G.plainP.mp h x (Set.mem_univ x))
  intro x t
  rw [onArc,onArc,b]
  cases M x <;> cases t <;> rfl

variable [Fintype D]

/-- Along each face an even number of darts are outside H. -/
structure Parity (G : Hypermap D) [Fintype D] (H : D → Bool) : Prop where
  both : Both G H
  even : ∀ x, countOpen G.face H x (order G.face x) % 2 = 0

lemma Perfect.flat (h : G.PlainCubic) (p : Perfect G M) : (putFace G M).Flat := by
  refine ⟨twice h.plain p.both,?_,stay _⟩
  apply return_three (fun x => G.cubicP.mp h.cubic x (Set.mem_univ x))
  intro x t
  change (((t ^^ (! M (G.node x))) ^^ (! M (G.node (G.node x)))) ^^
    (! M (G.node (G.node (G.node x))))) = t
  rw [G.cubic_eq h.cubic]
  rcases p.one x with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] <;> cases t <;> rfl

lemma Parity.flat (h : G.Plain) (p : Parity G H) : (putNode p.both).Flat :=
  ⟨twice h p.both,stay _,(lap_iff G.faceI H).mpr p.even⟩

end Pairing

end Xinghan.Plane
