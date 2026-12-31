import RimProbePipeDual

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

def poleWeight (a : Bool) : ℤ := if a then 1 else -1

def signLoad (s : Site G → Bool) (i : Site G) :=
  2 * poleWeight (s i)

def sameEnds (G : Hypermap D) (s : Site G → Bool) (e : D) : Bool :=
  decide (s (sourceAt G e) = s (targetAt G e))

lemma sameEnds.both (h : G.Plain) (s : Site G → Bool) :
    Both G (sameEnds G s) := by
  intro a
  simp [sameEnds,targetAt,G.plain_eq h,eq_comm]

omit [Fintype D] in
lemma sameEnds.move (G : Hypermap D) (s : Site G → Bool) (e : D) :
    s (targetAt G e) = (s (sourceAt G e) ^^ (!sameEnds G s e)) := by
  unfold sameEnds
  cases s (sourceAt G e) <;> cases s (targetAt G e) <;> decide

lemma sourceAt.face (h : G.Plain) (e : D) : sourceAt G (G.face e) = targetAt G e := by
  have a := G.edgeK (G.edge e)
  rw [G.plain_eq h] at a
  exact (same_site G _).symm.trans (congrArg (sourceAt G) a)

end Frontier

end Xinghan.Plane
