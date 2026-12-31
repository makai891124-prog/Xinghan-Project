import RimProbePipeOneGap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

variable {u v : Site G}

structure openPairFlow (G : Hypermap D) (f : D → ℤ) (e : D) : Prop where
  unit : UnitStream G f
  distinct : sourceAt G e ≠ targetAt G e
  idle : f e = 0
  left : divergence G f (sourceAt G e) = 0
  right : divergence G f (targetAt G e) = 0
  rest : ∀ i, i ≠ sourceAt G e → i ≠ targetAt G e →
    divergence G f i = 2 ∨ divergence G f i = -2

def plugSign (G : Hypermap D) (f : D → ℤ) (e : D) (i : Site G) : Bool :=
  if sourceAt G e = i then true else decide (0 < divergence G f i)

omit [Fintype D] in
lemma openPairFlow.lo (a : openPairFlow G f e) :
    plugSign G f e (targetAt G e) = false := by
  simp [plugSign,a.distinct,a.right]

theorem openPairFlow.plug (h : G.PlainCubic) (a : openPairFlow G f e) :
    oneOff G (sendOne G f e) (plugSign G f e) e := by
  refine ⟨⟨a.unit.send h.plain (by rw [a.idle]; decide),?_⟩,by simp [plugSign],a.lo,?_⟩
  · intro i
    rw [sendOne.balance h.cubic]
    by_cases r : sourceAt G e = i
    · subst i
      simp [signLoad,poleWeight,plugSign,unitAt,a.left,a.distinct.symm]
    by_cases q : targetAt G e = i
    · subst i
      simp [signLoad,poleWeight,unitAt,a.right,a.distinct,a.lo]
    rcases a.rest i (Ne.symm r) (Ne.symm q) with k|k <;>
      simp [signLoad,poleWeight,plugSign,unitAt,r,q,k]
  have w := (G.plainP.mp h.plain e (Set.mem_univ _)).2
  simp [sendOne,a.idle,w.symm]

end Frontier

end Xinghan.Plane
