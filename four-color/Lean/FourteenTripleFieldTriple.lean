import FourteenTripleFieldProduct

/-! 三份实现同时参与的内点判据。分别在三个顶点观察两两差异，无法替代同一点的乘积。 -/

namespace Xinghan.Joint.TripleField

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
variable {p q : V → Int}

open Xinghan.Joint.FanField
variable {σ τ ρ : V → V → V → Int} {g : V → Color}
open Xinghan.Shadow (next atSeat)
open Xinghan.Fixed (pos)
open Xinghan.Joint.SignField
variable {o : Seat} {Q R S T : Seat → Int} {m n h : Int}
open Xinghan.Joint.RimSignal
variable {A B C : V → V → V → Prop}
open Xinghan.Joint.Clusters

theorem incompatible (a : balanced Y fs σ) (b : balanced Y fs τ)
    (t : CyclicFace fs x y z) (u : delta σ τ x y z) : ¬delta σ (inverse τ) x y z := by
  have i := a.sign _ _ _ t
  have j := b.sign _ _ _ t
  unfold delta inverse at *
  omega

theorem triple_exit (m : Completion.scene G s v Y fs)
    (a : balanced Y fs σ) (b : balanced Y fs τ) (c : balanced Y fs ρ)
    (ab : differs Y fs σ τ) (ac : differs Y fs σ ρ) (bc : differs Y fs τ ρ)
    (h : ∀ x, internal Y x → charge fs (product σ τ ρ) x = 0) : DoubleUse G v := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,j,k⟩ := partition a b c h
  have u := live m bad a b c ab ac bc i
  have r := live m bad a (negate b) c ab.neg ac bc.symm.neg.symm j
  have t := live m bad a b (negate c) ab ac.neg bc.neg k
  apply bad
  apply disjoint_three m a u r t
  · exact fun _ _ _ e p q => incompatible a b e p.1 q.1
  · exact fun _ _ _ e p q => incompatible a c e p.2 q.2
  exact fun _ _ _ e p q => incompatible a c e q.2 p.2

theorem interior_contact (m : Completion.scene G s v Y fs) (bad : ¬DoubleUse G v)
    (a : balanced Y fs σ) (b : balanced Y fs τ) (c : balanced Y fs ρ)
    (ab : differs Y fs σ τ) (ac : differs Y fs σ ρ) (bc : differs Y fs τ ρ) :
    ∃ x, internal Y x ∧ charge fs (product σ τ ρ) x ≠ 0 := by
  apply Classical.byContradiction
  intro no
  apply bad
  exact triple_exit m a b c ab ac bc (fun x e => Classical.byContradiction fun q => no ⟨x,e,q⟩)

end Xinghan.Joint.TripleField
