import RimProbeFoldWindow

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {A D J K W : Stamp} {i j t : Time}
variable {s r : Bool} {n : ℕ}

lemma MarkTriangle.early
    (d : MarkTriangle A D W) (a : Thinning A J) (b : Thinning D K)
    (p : ¬recent J (i+2)) (q : ¬recent K (i+2)) (e : A (i+2)) : False := by
  have t := d.ab.apart _ e
  have m := (a.window p).2.2 e
  have v : D (i+3) := by
    rcases m with m|m
    · have r := d.ab.late _ (a.source _ m)
      rcases r with r|r|r
      · exact (Thinning.advance d.ab a b p q ((a.window p).2.1 r)).resolve_left t
      · exact ((a.window p).1 r).elim
      unfold recent at r
      rw [plusStep,plusFour] at r
      exact (r.resolve_left t).resolve_right (b.window q).1
    exact (Thinning.advance d.ab a b p q m).resolve_left t
  have u := b.source _ ((b.window q).2.1 v)
  have y := m.resolve_right (fun k => d.ba.apart _ u (a.source _ k))
  have h := (d.ac.soon i (a.source _ y)).resolve_left (d.ba.apart _ v)
  unfold recent at h
  rw [two_ticks,plusThree] at h
  exact h.elim (d.bc.apart _ u) (fun f => f.elim (d.ac.apart _ e) (d.bc.apart _ v))

lemma MarkTriangle.empty
    (d : MarkTriangle A D W) (a : Thinning A J) (b : Thinning D K)
    (p : ¬recent J (i+2)) (q : ¬recent K (i+2)) : ¬recent A (i+2) := by
  refine recent.none (d.early a b p q) ?_ ?_
  · rw [plusStep]
    intro m
    exact (Thinning.advance d.ab a b p q ((a.window p).2.1 m)).elim
      (d.swap.early b a q p) (d.ab.apart _ m)
  rw [plusFour]
  exact (a.window p).1

theorem MarkTriangle.round (d : MarkTriangle A D W) (a : Thinning A J) (b : Thinning D K) :
    Ten.Pair J K := by
  refine ⟨fun i u v => d.ab.apart i (a.source i u) (b.source i v),?_⟩
  intro i
  rw [show i=i-2+2 by simp]
  by_contra! g
  exact (d.ab.touch _).elim (d.empty a b g.1 g.2) (d.swap.empty b a g.2 g.1)
end Frontier

end Xinghan.Plane
