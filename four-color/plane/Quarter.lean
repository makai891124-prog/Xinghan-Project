import FiveTotals

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Shadow (Seat Ink)
open Shadow.Seat
variable {S : Finset V} {x : V}
open Shadow (Word atSeat)
variable {w : Word} {A : Reduction.Graph V} {y : Seat → V} {f : V → Boundary.Color}

variable {U : Tables V}

theorem partition_readings (k : Fixed.Wheel A x y) (h : StableAt A x U) :
    2 * U.card = fiveTotals y U (freeReading A x) + fiveTotals y U (evenReading A x) +
      fiveTotals y U (oddReading A x) := by
  rw [← totals_readings k h]
  have split (i : Seat) : (∑ f ∈ U, isReading (Fixed.pos y i) f) =
      (∑ f ∈ U, freeReading A x (Fixed.pos y i) f) +
      (∑ f ∈ U, evenReading A x (Fixed.pos y i) f) +
      (∑ f ∈ U, oddReading A x (Fixed.pos y i) f) := by
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun f _ => categories A x _ f)
  simp only [fiveTotals,addFive,split]
  omega

theorem four_exits (k : Fixed.Wheel A x y) (h : StableAt A x U) :
    4 * exits y U = fiveTotals y U (freeReading A x) +
      2 * fiveTotals y U (evenReading A x) := by
  have a := totals_exits k h
  have b := exits_at_origin (k.view p) h
  have c := exits_at_origin (k.view q) h
  have d := exits_at_origin (k.view r) h
  have e := exits_at_origin (k.view s) h
  have f := exits_at_origin (k.view t) h
  simp only [fiveTotals,addFive] at a ⊢
  omega

theorem quarter_iff (k : Fixed.Wheel A x y) (h : StableAt A x U) :
    U.card ≤ 4 * exits y U ↔
    fiveTotals y U (oddReading A x) ≤ fiveTotals y U (freeReading A x) +
      3 * fiveTotals y U (evenReading A x) := by
  have s := partition_readings k h
  have e := four_exits k h
  omega

theorem sealed_iff (k : Fixed.Wheel A x y) (h : StableAt A x U) :
    exits y U = 0 ↔ 2 * U.card = fiveTotals y U (oddReading A x) := by
  have s := partition_readings k h
  have e := four_exits k h
  omega

theorem count_twins (k : Fixed.Wheel A x y) (h : StableAt A x U) :
    (∑ f ∈ U, twins (f ∘ y)) = U.card + exits y U := by
  have one : (∑ _f ∈ U, (1 : ℕ)) = U.card := by simp
  rw [←one,exits,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun f hf => twin_formula k (h.valid f hf))

theorem quarter_twins (k : Fixed.Wheel A x y) (h : StableAt A x U) :
    U.card ≤ 4 * exits y U ↔ 5 * U.card ≤ 4 * (∑ f ∈ U, twins (f ∘ y)) := by
  rw [count_twins k h]
  omega

end Xinghan.Plane
