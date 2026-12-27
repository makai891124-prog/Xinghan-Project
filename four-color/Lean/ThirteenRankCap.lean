import ThirteenRankCost

/-! 每条实边在每个方向上总费用至多二。先按顶点再按行求和，转成总度数上界。 -/

namespace Xinghan.Joint.Rank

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
open Xinghan.Joint.Omit
variable {π : V → V}
open Xinghan.Joint.Transfer

theorem double_mass {α : Type} (s : List α) (g : α → Nat) :
    mass s (fun i => 2 * g i) = 2 * mass s g := by
  induction s with
  | nil => rfl
  | cons i s ih => rw [mass_cons,mass_cons,ih]; omega

theorem cost_at (p : atlas G fs) (s : List V) (i : V) :
    mass fs (fun r => point_cost G s r i) ≤ 2 * (neighbors G.edge s i).length := by
  rw [show mass fs (fun r => point_cost G s r i) =
    mass (neighbors G.edge s i) (fun j => mass fs (fun r => (r (unitEdge i j)).natAbs)) from
    transpose fs (neighbors G.edge s i) (fun r j => (r (unitEdge i j)).natAbs)]
  exact mass_cap (fun j _ => p.load _ j)

theorem cost_cap (p : atlas G fs) (s : List V) :
    mass fs (cost G s) ≤ 2 * degreeSum G.edge s := by
  unfold cost
  rw [transpose]
  have k := mass_le (s := s) (fun i _ => cost_at p s i)
  rw [double_mass] at k
  exact k

theorem row_limits (u : Supports G s) (p : atlas G fs) (a : ∀ r ∈ fs, active r) :
    3 * fs.length ≤ degreeSum G.edge s ∧
      (triangle_free G → 4 * fs.length ≤ degreeSum G.edge s) := by
  have upper := cost_cap p s
  unfold mass at upper
  constructor
  · have t := Euler.sum_lower (cost G s) 6 fs
      (fun f m => (cost_min u (p.ok f m) (a f m)).1)
    omega
  intro h
  have t := Euler.sum_lower (cost G s) 8 fs
    (fun f m => (cost_min u (p.ok f m) (a f m)).2 h)
  omega

end Xinghan.Joint.Rank
