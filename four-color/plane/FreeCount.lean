import AcrossPair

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

abbrev Tables (V : Type) := Finset (V → Boundary.Color)
variable {U : Tables V}

/-- Only at neighbours of the centre is closure under a whole-component
    switch requested. The set may be much smaller than all colourings. -/
structure StableAt (A : Reduction.Graph V) (x : V) (U : Tables V) : Prop where
  valid : ∀ f ∈ U, Fixed.Good A x f
  closed : ∀ f ∈ U, ∀ j, A.edge x j → ∀ a b,
    Kempe.switchAt (Reduction.cut A x).edge f a b j ∈ U

lemma stable_set {X : Type} (P : Finset X) (s : X → X) (inv : ∀ i, s (s i) = i)
    (land : ∀ i ∈ P, s i ∈ P) (v : X → ℕ) :
    ∑ i ∈ P, v (s i) = ∑ i ∈ P, v i := by
  apply Finset.sum_bij (fun i _ => s i)
  · exact land
  · intro i _ j _ e
    exact (inv i).symm.trans ((congrArg s e).trans (inv j))
  · exact fun j hj => ⟨s j,land j hj,inv j⟩
  · exact fun _ _ => rfl

def apartReading (A : Reduction.Graph V) (x : V) (y : Seat → V) (f : V → Boundary.Color) :=
  PairedView (f ∘ y) ∧ ¬acrossPair (Reduction.cut A x).edge y f

def openFree (A : Reduction.Graph V) (x : V) (y : Seat → V) (f : V → Boundary.Color) :=
  if apartReading A x y f then openBit (f ∘ y) else 0

lemma free_forward (k : Fixed.Wheel A x y) (h : Fixed.Good A x f)
    (m : apartReading A x y f) :
    apartReading A x y (exchangePair (Reduction.cut A x).edge y f) :=
  ⟨exchange_retains _ (wheel_clean k h) m.1,fun e => m.2 ((exchange_across _ _ _).mp e)⟩

lemma free_iff (k : Fixed.Wheel A x y) (h : Fixed.Good A x f) :
    apartReading A x y (exchangePair (Reduction.cut A x).edge y f) ↔
    apartReading A x y f := by
  refine ⟨fun e => ?_,free_forward k h⟩
  have t := free_forward k (switched_good h y) e
  rwa [exchange_both] at t

lemma open_transfer (k : Fixed.Wheel A x y) (h : Fixed.Good A x f) :
    openFree A x y f + openFree A x y (exchangePair (Reduction.cut A x).edge y f) =
      tally (apartReading A x y f) := by
  unfold openFree
  by_cases e : apartReading A x y f
  · rw [ite_eq_left e,ite_eq_left (free_forward k h e),tally_yes e,openBit,openBit,
      paired_switch k h e.1 e.2]
    by_cases t : Vacancy (f ∘ y) <;> simp [t]
  · have n := mt (free_iff k h).mp e
    rw [ite_eq_right e,ite_eq_right n,tally_no e]

theorem free_count (k : Fixed.Wheel A x y) (h : StableAt A x U) :
    2 * (∑ f ∈ U, openFree A x y f) = ∑ f ∈ U, tally (apartReading A x y f) := by
  have closed (f) (hf : f ∈ U) : exchangePair (Reduction.cut A x).edge y f ∈ U :=
    h.closed _ hf _ (k.spoke q) _ _
  have same := stable_set U _ (exchange_both _ _) closed (openFree A x y)
  rw [two_mul]
  conv => lhs; rhs; rw [← same]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun f hf => open_transfer k (h.valid f hf))

end Xinghan.Plane
