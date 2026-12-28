import FourteenTripleFieldLive

/-! 三份符号逐面相乘。内点处的三重乘积之和恰测出两次变化的交叠量。 -/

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

def product (σ τ ρ : V → V → V → Int) (x y z : V) :=
  σ x y z * τ x y z * ρ x y z

theorem product_flip (a : balanced Y fs σ) (b : balanced Y fs τ) (c : balanced Y fs ρ)
    (t : CyclicFace fs x y z) :
    product σ τ ρ x y z = Clusters.flip (Clusters.flip σ (delta σ τ)) (delta σ ρ) x y z := by
  have u := exchange a b t
  have v := exchange a c t
  have e : σ x y z * σ x y z = 1 := by
    rcases a.sign _ _ _ t with h|h <;> rw [h] <;> rfl
  unfold product
  rw [← u,← v]
  unfold Clusters.flip
  split <;> split <;> simp [Int.neg_mul,Int.mul_neg,e]

theorem mixed_read (a : balanced Y fs σ) (b : balanced Y fs τ) (c : balanced Y fs ρ)
    (h : internal Y x) :
    charge fs (product σ τ ρ) x = charge fs (part σ (cell σ τ ρ)) x := by
  rw [agree_charge (fun _ _ _ t => product_flip a b c t),flip_effect,mixed,
    exchanged a b,potential a c,b.close _ h,c.close _ h,a.close _ h]
  unfold cell charge
  omega

theorem invert_middle (σ τ ρ : V → V → V → Int) :
    product σ (inverse τ) ρ = inverse (product σ τ ρ) := by
  funext x y z
  simp [inverse,product,Int.mul_neg,Int.neg_mul]

theorem invert_last (σ τ ρ : V → V → V → Int) :
    product σ τ (inverse ρ) = inverse (product σ τ ρ) := by
  funext x y z
  simp [inverse,product,Int.mul_neg]

theorem partition (a : balanced Y fs σ) (b : balanced Y fs τ) (c : balanced Y fs ρ)
    (h : ∀ x, internal Y x → charge fs (product σ τ ρ) x = 0) :
    neutral Y fs σ (cell σ τ ρ) ∧ neutral Y fs σ (cell σ (inverse τ) ρ) ∧
    neutral Y fs σ (cell σ τ (inverse ρ)) := by
  constructor
  · intro x n
    rw [← mixed_read a b c n,h x n]
  constructor
  · intro x n
    rw [← mixed_read a (negate b) c n,invert_middle,neg_charge,h x n]
    rfl
  intro x n
  rw [← mixed_read a b (negate c) n,invert_last,neg_charge,h x n]
  rfl

end Xinghan.Joint.TripleField
