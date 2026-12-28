import FourteenDiskDualPad

/-! 同一边集的每个核向量都给出一个偶流。在圆盘上，一份面势同时处理边界与内部。 -/

namespace Xinghan.Joint.DiskDual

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

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum

open AdjacencySum (simple link)
variable {r : V → Bool} {f₀ g₀ : V → Int}

open KernelMatrix (A)
open AdjacencySum (presents)
open StripFlow (sheet)
open Xinghan.Joint.Forms (constantOn dot probe)
open Xinghan.Joint.BinaryRows (works)
variable {P T : V → V → Int} {L : (V → V → Int) → Int} {J : Seat → V}


noncomputable def diff (p : V → Bool) (x y : V) := one (p x) - one (p y)

theorem pair_bit (a b : Bool) : one (a && b) = one a * one b := by
  cases a <;> cases b <;> rfl

theorem orthogonal (a : inside s D) (nd : s.Nodup) (d : closed D) (u : kernel D p)
    (w : ∀ x y, (x,y) ∈ D → W x y % 2 = diff q x y % 2) :
    dot D (diff p) W % 2 = 0 := by
  have l := Cancellation.pair a nd u q
  have k := Cancellation.pair a nd d (fun x => p x && q x)
  let U := fun x y => atEnd (opposite p) q x y + atEnd ones (fun z => p z && q z) x y
  have j : total D U % 2 = 0 := by unfold U; rw [total_add]; omega
  refine Eq.trans (ParityMarks.total_mod ?_) j
  intro x y i
  rw [Int.mul_emod, w x y i,← Int.mul_emod]
  simp only [U,diff,atEnd,opposite,ones,pair_bit,Int.mul_one,Int.sub_mul,Int.mul_sub]
  rw [Int.mul_comm (one (q x)),Int.mul_comm (one (q y))]
  omega

theorem flat_bit (m : sheet G v Y fs) (h : Gauge.skew (cut G v) 2 W) (r : Gauge.flat fs 2 W) :
    ∃ q : V → Bool, ∀ x y, (cut G v).edge x y → W x y % 2 = diff q x y % 2 := by
  obtain ⟨p,k⟩ := StripFlow.integral m 2 W h r
  refine ⟨fun x => Gauge.parity (p x),fun x y e => ?_⟩
  have u := k x y e
  rw [Int.dvd_iff_emod_eq_zero] at u
  simp only [diff,ParityMarks.bit]
  omega

theorem potential (m : sheet G v Y fs) (a : inside s D) (nd : s.Nodup) (j : simple D)
    (b : ∀ x y, (x,y) ∈ D → (cut G v).edge x y) (d : closed D) (u : kernel D p) :
    ∃ P, constantOn fs P ∧ (∀ x y, (x,y) ∉ fs.flatMap sides → P x y = 0) ∧
      ∀ x y, (P x y - P y x) % 2 = A D x y * diff p x y % 2 := by
  have h : ∀ W, (∀ x y, W x y = -W y x) → works fs W → dot D (diff p) W % 2 = 0 := by
    intro W t k
    have r : Gauge.skew (cut G v) 2 W := fun x y _ => by have := t x y; omega
    obtain ⟨q,f⟩ := flat_bit m r (BinaryRows.flat_of k)
    exact orthogonal (q := q) a nd d u fun x y e => f x y (b x y e)
  obtain ⟨P,c,f⟩ := whole m (Forms.right_sum D _) h
  refine ⟨_,restricted c,fun x y t => by simp [pad,t],fun x y => ?_⟩
  have r := f x y
  unfold diff at r ⊢
  rw [simple_delta j p,difference (SmallControl.sides_once m.wheel m.shortest)] at r
  exact r.symm

end Xinghan.Joint.DiskDual
