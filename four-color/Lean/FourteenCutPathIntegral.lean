import FourteenCutPathPatch

/-! 两个外端点之间的路给出阶跃势。势在走不到的边上保持不变。 -/

namespace Xinghan.Joint.CutPath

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
variable {r t : Int}
open Xinghan.Joint.Winding
open Xinghan.Joint.TripleField
open Xinghan.Joint.Clusters (part)
variable {A B C : V → V → V → Prop} {θ : V → V → V → Int}
open Xinghan.Joint.Pieces
variable {e f : Edge V}
open Xinghan.Joint.Axis
variable {i j i₁ i₂ i₃ i₄ : Seat} {α β : Int} {J K : V → V → Int}
variable {F : V → V → Prop} {g₁ : Edge V}

theorem rim_inj (w : Fixed.Wheel G v Y) : Function.Injective Y := by
  intro i j h
  have d := (w.view i).rim.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,pos,atSeat] at d
  have u := circle i j
  grind only

theorem pin_value (m : Completion.scene G s v Y fs) (i j : Seat) :
    pin (edge Y i) (Y j) (Y (next j)) = if i = j then 1 else 0 := by
  have h := amended m i (a := Y j) (b := Y (next j)) (actual m j).1
  rw [pin,h,Int.add_zero]
  by_cases e : i = j
  · subst j
    simp [dot,edge]
  have n : Y j ≠ Y i := fun q => e (rim_inj m.wheel q).symm
  simp [dot,edge,n,e]

structure step (G : Graph V) (F : V → V → Prop) (Y : Seat → V) (i j : Seat)
    (p : V → Int) : Prop where
  off : ∀ a b, G.edge a b → ¬F a b → p a = p b
  ends : ∀ k, p (Y (next k)) - p (Y k) =
    (if i = k then 1 else 0) - (if j = k then 1 else 0)

theorem integrate (m : Completion.scene G s v Y fs) (d : undirected (cut G v) F)
    (r : passes fs F (edge Y i) (edge Y j)) : ∃ p, step (cut G v) F Y i j p := by
  have x : F (Y i) (Y (next i)) := by
    have l {e f : Edge V} (t : passes fs F e f) : F e.1 e.2 := by
      induction t with
      | start h => exact h
      | step _ _ _ ih => exact ih
    exact l r
  obtain ⟨J,u⟩ := along m d r
  obtain ⟨p,a⟩ := on_disk m 0 _ u.skew (u.flat m)
  have t (x y : V) (e : (cut G v).edge x y) :
      p y - p x = patch J (edge Y i) (edge Y j) x y := by
    obtain ⟨k,h⟩ := a x y e
    omega
  refine ⟨p,?_,?_⟩
  · intro y z e f
    have b := t _ _ e
    rw [no_change m d u x r.ends f] at b
    omega
  intro k
  have n := u.balance (Y k) (Y (next k))
  rw [u.outside _ _ (actual m k).2,pin_value m,pin_value m,Int.add_zero] at n
  rw [t _ _ (m.wheel.edge k),original m _ _ (actual m k).1,n]

end Xinghan.Joint.CutPath
