import Quarter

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

theorem exit_at (k : Fixed.Wheel A x y) (h : Fixed.Good A x f)
    (v : Vacancy (f ∘ y)) : Boundary.Colorable A.edge := by
  obtain ⟨b,no⟩ := v
  apply Reduction.restore (k:=b) h
  intro i hi
  have m := (k.rim.2 i).mpr hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact no p
  · exact no q
  · exact no r
  · exact no s
  · exact no t

theorem some_exit (k : Fixed.Wheel A x y) (h : StableAt A x U)
    (pos : 0 < exits y U) : Boundary.Colorable A.edge := by
  by_contra bad
  have nil (f) (hf : f ∈ U) : openBit (f ∘ y) = 0 :=
    ite_eq_right (fun t => bad (exit_at k (h.valid _ hf) t))
  exact (ne_of_gt pos) (Finset.sum_eq_zero nil)

theorem equal_odd_if_blocked (k : Fixed.Wheel A x y) (h : StableAt A x U)
    (bad : ¬Boundary.Colorable A.edge) :
    2 * U.card = fiveTotals y U (oddReading A x) := by
  apply (sealed_iff k h).mp
  exact Nat.eq_zero_of_not_pos (fun t => bad (some_exit k h t))

variable [Fintype V]

def everyRecord (A : Reduction.Graph V) (x : V) : Tables V :=
  Finset.univ.filter (Fixed.Good A x)

theorem whole_stable (A : Reduction.Graph V) (x : V) :
    StableAt A x (everyRecord A x) := by
  refine ⟨fun _ hf => (Finset.mem_filter.mp hf).2,?_⟩
  intro f hf j _ a b
  have u : Fixed.Good A x f := (Finset.mem_filter.mp hf).2
  have good : Kempe.Proper (Reduction.cut A x).edge f := fun {_ _} e => u _ _ e
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ _ e => Kempe.switchAt_proper good a b j e⟩

theorem solution_counts (k : Fixed.Wheel A x y) (sol : Boundary.Colorable A.edge) :
    0 < exits y (everyRecord A x) := by
  obtain ⟨f,h⟩ := sol
  have v : Vacancy (f ∘ y) := ⟨f x,fun i => (h _ _ (k.spoke i)).symm⟩
  have lo : f ∈ everyRecord A x :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ _ e => h _ _ e.1⟩
  have n : openBit (f ∘ y) = 1 := ite_eq_left v
  have q := Finset.single_le_sum (f:=fun g => openBit (g ∘ y))
    (fun _ _ => Nat.zero_le _) lo
  have p : 0 < openBit (f ∘ y) := n.symm ▸ (by decide : 0 < (1 : ℕ))
  exact lt_of_lt_of_le p q

end Xinghan.Plane
