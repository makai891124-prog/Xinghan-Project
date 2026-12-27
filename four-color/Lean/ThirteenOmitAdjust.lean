import ThirteenInsertResult

/-! 在删边图上相同的两份读数，只差被删边上的整数倍单位读数。 -/

namespace Xinghan.Joint.Omit

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse Xinghan.Joint.Excursion
open Xinghan.Joint.FillRim (triangular)
variable {K M R : V → Prop} {m n : V}

open Xinghan.Joint.Meetings
open Xinghan.Joint.Crossing (skew)
open Xinghan.Flux (Integrates)
variable {rows : List (List (Edge V))}
open Xinghan.Joint.Cover
open Xinghan.Joint.FillRim (addEdge add_support)
variable {fs ts us : List (functional V)} {f g q : functional V} {I J : fieldOf V} {o : V}
open Xinghan.Joint.Insert
open Xinghan.Joint.Crossing (skip degree_drop)
open Xinghan.Euler (degreeSum neighbors mem_neighbors)

theorem skip_null (r : (skip G x y).edge i j) : unitEdge x y i j = 0 :=
  ignore_edge (G := skip G x y) (fun h => h.2.1 ⟨rfl,rfl⟩) r

theorem shift_at (e : x ≠ y) (W : fieldOf V) (n : Int) :
    shift W (unitEdge x y) n x y = W x y + n := by
  simp [shift,unitEdge,unitOf,e,Ne.symm e]

theorem adjust_one (w : skew W) (t : skew I) (e : x ≠ y)
    (p : ∀ i j, (skip G x y).edge i j → W i j = I i j) :
    ∀ i j, G.edge i j → shift W (unitEdge x y) (I x y - W x y) i j = I i j := by
  have a : shift W (unitEdge x y) (I x y - W x y) x y = I x y := by
    rw [shift_at e]
    omega
  intro i j m
  by_cases k : i = x ∧ j = y
  · obtain ⟨rfl,rfl⟩ := k
    exact a
  by_cases l : i = y ∧ j = x
  · obtain ⟨rfl,rfl⟩ := l
    rw [shift_skew w (unit_skew j i) _ i j,a,t i j]
  have u : (skip G x y).edge i j := ⟨m,k,l⟩
  unfold shift
  rw [skip_null u,p i j u,Int.mul_zero,Int.add_zero]

theorem independent (v : valid G f) (e : G.edge x y) (h : f (unitEdge x y) = 0) :
    valid (skip G x y) f := by
  refine ⟨v.lin,v.zero,?_⟩
  intro W T w t p
  have d : x ≠ y := by rintro rfl; exact G.irr _ e
  have z := v.on (shift_skew w (unit_skew x y) _) t (adjust_one w t d p)
  rwa [v.lin,h,Int.mul_zero,Int.add_zero] at z

theorem bad_shift (b : ¬Integrates (skip G x y).edge W) (n : Int) :
    ¬Integrates G.edge (shift W (unitEdge x y) n) := by
  rintro ⟨ψ,p⟩
  apply b
  refine ⟨ψ,fun i j t => ?_⟩
  have h := p i j t.1
  unfold shift at h
  rwa [skip_null t,Int.mul_zero,Int.add_zero] at h

end Xinghan.Joint.Omit
