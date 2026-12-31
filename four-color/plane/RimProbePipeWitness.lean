import RimProbePipeDebit

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

def oneBarrier (G : Hypermap D) (f : D → ℤ) (i j : Site G)
    (U : Finset (Site G)) : Prop :=
  i ∈ U ∧ j ∉ U ∧ ∀ x, sourceAt G x ∈ U → targetAt G x ∉ U → f x = 1

theorem shortByOne.block (h : G.PlainCubic) (a : shortByOne G f b i j)
    (U : Finset (Site G)) :
    0 < cutDefect G b U ↔ oneBarrier G f i j U := by
  rw [a.defect h,oneBarrier,←a.toUnitStream.reserve_zero]
  have t := a.toUnitStream.reserve_nn U
  by_cases x : i ∈ U <;> by_cases y : j ∈ U <;>
    simp [insideMark,x,y] <;> omega

theorem shortByOne.pass (h : G.PlainCubic) (a : shortByOne G f b i j) :
    fitsCuts G b ↔ ¬ ∃ U, oneBarrier G f i j U := by
  simp only [fitsCuts,a.total h,true_and,←a.block h,cutDefect,not_exists,not_lt,sub_nonpos]

theorem shortByOne.full (h : G.PlainCubic) (a : shortByOne G f b i j)
    (d : oneBarrier G f i j U) : cutDefect G b U = 1 := by
  have p := (a.block h U).mpr d
  have k := a.upper h U
  omega

end Frontier

end Xinghan.Plane
