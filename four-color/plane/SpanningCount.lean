import TintArea

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}
variable {f : V → Hue} {u v w : Hue} {A : Reduction.Graph V}
open Fin.CommRing
variable {E H : Finset (V × V)}

/-- Alternating spanning-subgraph sum evaluated in the prime field of order three. -/
def spanSum (K : Finset V) (b : V) (E : Finset (V × V)) : Digit :=
  ∑ H ∈ E.powerset, if spansFrom K b H then (-1 : Digit) ^ H.card else 0

lemma vanish_three {n : ℕ} (h : 3 ∣ n) : (n : Digit) = 0 := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.cast_mul,show ((3 : ℕ) : Digit) = 0 from rfl,zero_mul]

variable [Fintype V]

theorem spanning_count (nb : b ∉ K) (d : dry K E) :
    (((shadesAt K b).filter (unlike E)).card : Digit) = spanSum K b E := by
  rw [inclusion_counts,spanSum]
  apply Finset.sum_congr rfl
  intro H h
  have u : dry K H := fun e m => d e (Finset.mem_powerset.mp h m)
  by_cases a : spansFrom K b H
  · rw [ite_eq_left a,connected_count a nb u,Nat.cast_one,mul_one]
  · have w : ∃ P, closedArea K b H P ∧ ∃ i, P i := by
      by_contra no
      exact a (fun P p i t => no ⟨P,p,i,t⟩)
    obtain ⟨P,p,i,t⟩ := w
    rw [ite_eq_right a,vanish_three (split_count p t),mul_zero]

end Xinghan.Plane
