import ThirteenOrderResult

/-! 有向边表。先在同一对端点上消去相反出现，再谈必经的单边。 -/

namespace Xinghan.Joint.Stream

open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

def total (E : List (V × V)) (W : V → V → Int) :=
  (E.map fun e => W e.1 e.2).sum

theorem total_cons (a b : V) (E : List (V × V)) (W : V → V → Int) :
    total ((a,b) :: E) W = W a b + total E W := by simp [total]

theorem total_append (E D : List (V × V)) (W : V → V → Int) :
    total (E ++ D) W = total E W + total D W := by simp [total]

theorem total_on (h : ∀ a b, (a,b) ∈ E → W a b = T a b) : total E W = total E T := by
  unfold total
  exact congrArg List.sum (List.map_congr_left (fun ⟨a,b⟩ m => h a b m))

theorem total_add (E : List (V × V)) (W T : V → V → Int) :
    total E (fun a b => W a b + T a b) = total E W + total E T := by
  induction E with
  | nil => rfl
  | cons p _ ih => cases p; simp only [total_cons,ih]; omega

theorem total_sub (E : List (V × V)) (W T : V → V → Int) :
    total E (fun a b => W a b - T a b) = total E W - total E T := by
  induction E with
  | nil => rfl
  | cons p _ ih => cases p; simp only [total_cons,ih]; omega

theorem total_zero (E : List (V × V)) : total E (fun _ _ => 0) = 0 := by
  induction E with
  | nil => rfl
  | cons p _ ih => cases p; simp [total_cons,ih]

noncomputable def unitEdge (a b i j : V) : Int :=
  unitOf (i = a ∧ j = b) - unitOf (j = a ∧ i = b)

noncomputable def flow (E : List (V × V)) (a b : V) : Int := total E (unitEdge a b)

theorem unit_skew (a b : V) : skew (unitEdge a b) := by
  intro i j
  unfold unitEdge
  omega

theorem flow_skew (E : List (V × V)) : skew (flow E) := by
  intro a b
  unfold flow
  induction E with
  | nil => rfl
  | cons p _ ih =>
    cases p
    simp only [total_cons,unitEdge, and_comm]
    omega

theorem positive_mem (h : 0 < flow E a b) : (a,b) ∈ E := by
  unfold flow at h
  induction E with
  | nil => exact (Int.lt_irrefl _ h).elim
  | cons p _ ih =>
    obtain ⟨u,v⟩ := p
    rw [total_cons] at h
    by_cases k : u = a ∧ v = b
    · simp [k.1,k.2]
    have m : unitEdge a b u v ≤ 0 := by simp [unitEdge,unitOf,k]; split <;> omega
    exact List.mem_cons_of_mem _ (ih (by omega))

end Xinghan.Joint.Stream
