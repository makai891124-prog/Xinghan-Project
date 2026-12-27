import ThirteenOmitSign

/-! 若单边读数不能积分，两份检出数据恰好用尽二单位，其他行在该边严格为零。 -/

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

theorem sign_unit {z : Int} (m : 0 < signal z) (k : z.natAbs ≤ 1) : sign z := by
  unfold sign
  have h : z ≠ 0 := by rintro rfl; simp [signal] at m
  omega

theorem pair_of_bad (p : atlas G fs) (b : ¬Integrates G.edge (unitEdge x y)) :
    ∃ f g ts, fs.Perm (f :: g :: ts) ∧ sign (f (unitEdge x y)) ∧
      sign (g (unitEdge x y)) ∧ ∀ r ∈ ts, r (unitEdge x y) = 0 := by
  have h := p.find _ (unit_skew x y) b
  let cost := fun r : functional V => signal (r (unitEdge x y))
  obtain ⟨f,l,w,m⟩ := mass_pick (f := cost) (l₁ := fs) (by unfold cost; omega)
  have one : cost f ≤ 1 := by unfold cost signal; split <;> omega
  change 2 ≤ mass fs cost at h
  rw [mass_perm w,mass_cons] at h
  obtain ⟨g,t,z,n⟩ := mass_pick (f := cost) (l₁ := l) (by omega)
  have perm := w.trans (z.cons f)
  have t₀ := p.load x y
  rw [mass_perm perm,mass_cons,mass_cons] at t₀
  change 0 < signal (f (unitEdge x y)) at m
  change 0 < signal (g (unitEdge x y)) at n
  have a : f (unitEdge x y) ≠ 0 := fun e => by simp [signal,e] at m
  have d : g (unitEdge x y) ≠ 0 := fun e => by simp [signal,e] at n
  refine ⟨f,g,t,perm,sign_unit m (by omega),sign_unit n (by omega),?_⟩
  intro r k
  have e := mass_single (f := fun r => (r (unitEdge x y)).natAbs) k
  omega

end Xinghan.Joint.Omit
