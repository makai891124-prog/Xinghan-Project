import FreeCount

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

def forcedAt (A : Reduction.Graph V) (x : V) (y : Seat → V) (f : V → Boundary.Color) :=
  PairedView (f ∘ y) ∧ acrossPair (Reduction.cut A x).edge y f

def evenReading (A : Reduction.Graph V) (x : V) (y : Seat → V) (f : V → Boundary.Color) :=
  tally (forcedAt A x y f ∧ f (y q) = f (y s))

def oddReading (A : Reduction.Graph V) (x : V) (y : Seat → V) (f : V → Boundary.Color) :=
  tally (forcedAt A x y f ∧ f (y q) ≠ f (y s))

def freeReading (A : Reduction.Graph V) (x : V) (y : Seat → V) (f : V → Boundary.Color) :=
  tally (apartReading A x y f)

def isReading (y : Seat → V) (f : V → Boundary.Color) := tally (PairedView (f ∘ y))
def readingExit (y : Seat → V) (f : V → Boundary.Color) := isReading y f * openBit (f ∘ y)

lemma categories (A : Reduction.Graph V) (x : V) (y : Seat → V) (f : V → Boundary.Color) :
    isReading y f = freeReading A x y f + evenReading A x y f + oddReading A x y f := by
  by_cases a : PairedView (f ∘ y) <;>
    by_cases b : acrossPair (Reduction.cut A x).edge y f <;>
    by_cases e : f (y q) = f (y s) <;>
    simp [isReading,freeReading,evenReading,oddReading,apartReading,forcedAt,tally,a,b,e]

lemma reading_exit_split (h : CleanRim (f ∘ y)) (A : Reduction.Graph V) (x : V) :
    readingExit y f = openFree A x y f + evenReading A x y f := by
  by_cases a : PairedView (f ∘ y)
  · have t := paired_exit h a
    by_cases b : acrossPair (Reduction.cut A x).edge y f <;>
      by_cases e : f (y q) = f (y s) <;>
      simp [readingExit,isReading,openBit,openFree,evenReading,apartReading,forcedAt,tally,a,b,t,
        comp_apply,e]
  · simp [readingExit,isReading,openFree,evenReading,apartReading,forcedAt,tally,a]

theorem exits_at_origin (k : Fixed.Wheel A x y) (h : StableAt A x U) :
    2 * (∑ f ∈ U, readingExit y f) =
      (∑ f ∈ U, freeReading A x y f) + 2 * (∑ f ∈ U, evenReading A x y f) := by
  have a := Finset.sum_congr (s₁:=U) (s₂:=U) (f:=readingExit y)
    (g:=fun f => openFree A x y f + evenReading A x y f)
    rfl (fun f hf => reading_exit_split (wheel_clean k (h.valid _ hf)) A x)
  rw [a,Finset.sum_add_distrib,mul_add,free_count k h]
  rfl

def fiveTotals (y : Seat → V) (U : Tables V)
    (m : (Seat → V) → (V → Boundary.Color) → ℕ) :=
  addFive (fun i => ∑ f ∈ U, m (Fixed.pos y i) f)

lemma sum_totals (y : Seat → V) (U : Tables V)
    (m : (Seat → V) → (V → Boundary.Color) → ℕ) :
    fiveTotals y U m = ∑ f ∈ U, addFive (fun i => m (Fixed.pos y i) f) := by
  simp only [fiveTotals,addFive,Finset.sum_add_distrib]

def exits (y : Seat → V) (U : Tables V) := ∑ f ∈ U, openBit (f ∘ y)

lemma totals_readings (k : Fixed.Wheel A x y) (h : StableAt A x U) :
    fiveTotals y U isReading = 2 * U.card := by
  rw [sum_totals]
  have r : (∑ _f ∈ U, (2 : ℕ)) = 2 * U.card := by rw [Finset.sum_const,smul_eq_mul,mul_comm]
  rw [← r]
  exact Finset.sum_congr rfl (fun f hf => two_readings k (h.valid _ hf))

lemma totals_exits (k : Fixed.Wheel A x y) (h : StableAt A x U) :
    fiveTotals y U readingExit = 2 * exits y U := by
  rw [sum_totals,exits,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro f hf
  have e (i : Seat) : openBit (f ∘ Fixed.pos y i) = openBit (f ∘ y) := by
    change openBit (viewAt (f ∘ y) i) = _
    rw [openBit,openBit,vacancy_view]
  rw [← two_readings k (h.valid f hf)]
  simp only [readings,readingExit,addFive,e,add_mul]
  rfl

end Xinghan.Plane
