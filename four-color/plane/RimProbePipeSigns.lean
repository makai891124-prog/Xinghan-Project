import RimProbePipeSides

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

def turnPair (s : Site G → Bool) (u v : Site G) (i : Site G) : Bool :=
  if u = i then false else if v = i then true else s i

omit [Fintype D] in
lemma turnPair.load (p : s u = true) (q : s v = false) (k : Site G) :
    signLoad (turnPair s u v) k =
    signLoad s k + 4 * (unitAt v k - unitAt u k) := by
  have d : u ≠ v := by rintro rfl; simp [p] at q
  by_cases m : u = k
  · subst k
    simp [unitAt,signLoad,turnPair,d.symm,p,poleWeight]
  by_cases n : v = k
  · subst k
    simp [unitAt,signLoad,turnPair,d,q,poleWeight]
  simp [unitAt,signLoad,turnPair,m,n]

lemma turnPair.total (p : s u = true) (q : s v = false) :
    (∑ k, signLoad (turnPair s u v) k) = ∑ k, signLoad s k := by
  simp only [turnPair.load p q,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_sub_distrib,unitAt.sum,sub_self,mul_zero,add_zero]

theorem turnPair.defect (p : s u = true) (q : s v = false) (U : Finset (Site G)) :
    cutDefect G (signLoad (turnPair s u v)) U =
      cutDefect G (signLoad s) U + 4 * (insideMark U v - insideMark U u) := by
  have k := wholeLoad.linear U (signLoad s) (unitAt v) (unitAt u) 4
  rw [wholeLoad.unit,wholeLoad.unit] at k
  rw [cutDefect,cutDefect,funext (turnPair.load p q),k]
  ring

end Frontier

end Xinghan.Plane
