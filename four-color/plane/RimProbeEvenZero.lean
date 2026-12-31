import RimProbeEvenSigns

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable {z : V → Bool} {e j : V × V}

variable [Fintype V]

theorem switchSum.value (E : Finset (V × V)) (x : V → Bool) :
    switchSum E x = if allEven E x then (2:ℤ)^gapParts E x else 0 := by
  by_cases q : allEven E x
  · rw [ite_eq_left q,switchSum]
    have a := Finset.sum_congr (s₁:=fixedRows E x) rfl (fun z h =>
      (show cutSign E z = 1 from ite_eq_left (q z h)))
    rw [a,Finset.sum_const,fixedRows.power]
    simp
  rw [ite_eq_right q]
  unfold allEven at q
  push Not at q
  obtain ⟨z,k,b⟩ := q
  exact switchSum.vanish k b

theorem switchSum.nonnegative (E : Finset (V × V)) (x : V → Bool) :
    0 ≤ switchSum E x := by
  rw [switchSum.value]
  split <;> positivity

def evenTrace (E : Finset (V × V)) (t : ℕ) : ℤ :=
  ∑ x ∈ shadeSet E t, switchSum E x

theorem evenTrace.total (E : Finset (V × V)) (t : ℕ) :
    evenTrace E t = ↑(∑ x ∈ cleanCuts E t, 2 ^ gapParts E x : ℕ) := by
  rw [evenTrace,cleanCuts,Finset.sum_filter]
  push_cast
  exact Finset.sum_congr rfl (fun x _ => switchSum.value E x)

end Frontier

end Xinghan.Plane
