import ThirteenOmitTwo

/-! 合并两行后，新图中每一份不能积分的读数仍至少有两行非零。 -/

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

theorem join_rows (p : atlas G (f :: g :: fs)) (e : G.edge x y)
    (a : sign (f (unitEdge x y))) (b : sign (g (unitEdge x y)))
    (q : ∀ r ∈ fs, r (unitEdge x y) = 0) :
    ∃ u, atlas (skip G x y) (u::fs) := by
  have fv := p.ok f (by simp)
  have gv := p.ok g (by simp)
  have tail : ∀ r ∈ fs, valid G r := fun r t => p.ok r (by simp [t])
  obtain ⟨k,d,h⟩ := sign_cancel a b
  have v := merge_valid fv gv d
  refine ⟨merge f g k,?_,?_,?_⟩
  · intro r m
    rcases List.mem_cons.mp m with rfl|m
    · exact independent v e h
    exact independent (tail _ m) e (q _ m)
  · intro i j
    have z := p.load i j
    rw [mass_cons,mass_cons] at z
    rw [mass_cons]
    have t := merge_bound d f g (unitEdge i j)
    omega
  intro W w no
  obtain ⟨n,t⟩ := switch_off fv a W
  have eq : g (shift W (unitEdge x y) n) = merge f g k W := by
    have z := v.lin W (unitEdge x y) n
    rw [h,Int.mul_zero,Int.add_zero] at z
    rw [←z]
    unfold merge
    rw [t,Int.mul_zero,Int.add_zero]
  have stable : mass fs (fun r => signal (r (shift W (unitEdge x y) n))) =
      mass fs (fun r => signal (r W)) := by
    apply mass_on
    intro r m
    rw [(tail r m).lin,q r m,Int.mul_zero,Int.add_zero]
  have z := p.find _ (shift_skew w (unit_skew x y) n) (bad_shift no n)
  rw [mass_cons,mass_cons,t,eq,stable,show signal 0 = 0 by simp [signal],Nat.zero_add] at z
  rwa [mass_cons]

end Xinghan.Joint.Omit
