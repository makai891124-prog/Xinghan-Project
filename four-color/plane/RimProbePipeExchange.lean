import RimProbePipeChangePair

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

theorem shortByOne.reverse (h : G.PlainCubic) (a : shortByOne G f (signLoad s) i j)
    (p : s u = true) (q : s v = false)
    (k : ∀ U, oneBarrier G f i j U → u ∈ U ∧ v ∉ U)
    (m : ¬fitsCuts G (signLoad (turnPair s u v))) :
    ∃ W, v ∈ W ∧ u ∉ W ∧
      restCap G f W + insideMark W j - insideMark W i ≤ 3 := by
  have r := mt (turnPair.test h a p q).mpr m
  have l : ¬∀ W, v ∈ W → u ∉ W → cutDefect G (signLoad s) W ≤ -4 :=
    fun d => r ⟨fun U z => k U ((a.block h U).mp z),d⟩
  push Not at l
  obtain ⟨W,b,c,d⟩ := l
  rw [a.defect h] at d
  exact ⟨W,b,c,by omega⟩

theorem shortByOne.exchange (h : G.PlainCubic)
    (a : shortByOne G f (signLoad s) i j)
    (p : s i = true) (q : s j = false) :
    fitsCuts G (signLoad (turnPair s i j)) ↔
      ∀ W, j ∈ W → i ∉ W → 3 ≤ restCap G f W := by
  rw [turnPair.test h a p q]
  have y : ∀ U, 0 < cutDefect G (signLoad s) U → i ∈ U ∧ j ∉ U := by
    intro U v
    have t := (a.block h U).mp v
    exact ⟨t.1,t.2.1⟩
  rw [winsCut,and_iff_right y]
  refine forall_congr' ?_
  intro W
  refine imp_congr_right fun r => imp_congr_right fun t => ?_
  rw [a.defect h]
  simp [insideMark,r,t]

end Frontier

end Xinghan.Plane
