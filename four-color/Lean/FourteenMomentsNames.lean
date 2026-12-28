import FourteenMomentsFactor

/-! 一次选定四个权值。对任意着色，每张三角形的四项是同一份基准表的排列。 -/

namespace Xinghan.Joint.Moments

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

open Xinghan.Joint.Chambers (tri spread net)
variable {L M : Type} {R S : V → V → Prop} {g : V → Color}
open Xinghan.Joint.Wiring
variable {p q : Slot V → L} {i₁ i₂ i₃ i₄ : Slot V}
variable {α β γ δ ι κ : Int} {u₁ u₂ u₃ : V → Int}

def palette : List Color := [(false,false),(false,true),(true,false),(true,true)]

theorem covers (a : Color) : a ∈ palette := by
  obtain ⟨x,y⟩ := a
  cases x <;> cases y <;> simp [palette]

theorem standard (a : Proper G.edge g) (t : tri G x y z) :
    (page (record g) x y z).Perm palette :=
  (FourReports.fill (fourth a t) (fun _ _ => covers _) rfl).symm

theorem named (a : Proper G.edge g) (t : tri G x y z) (f : Color → L) :
    (page (f ∘ record g) x y z).Perm (palette.map f) :=
  (standard a t).map f

theorem sum_eq {u w : List Int} (p : u.Perm w) : u.sum = w.sum := by
  induction p with
  | nil => rfl
  | cons _ _ i => rw [List.sum_cons,List.sum_cons,i]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ i j => exact i.trans j

def weigh : Color → Int
  | (false,false) => 1
  | (false,true) => -1
  | (true,false) => 2
  | (true,true) => -2

theorem centered (a : Proper G.edge g) (t : tri G x y z) :
    weigh (record g (gap x y z)) = gapValue (weigh (g x)) (weigh (g y)) (weigh (g z)) := by
  have h := sum_eq (named a t weigh)
  change weigh (g x) + (weigh (g y) + (weigh (g z) +
    (weigh (record g (gap x y z)) + 0))) = 0 at h
  unfold gapValue
  omega

theorem ten (a : Proper G.edge g) : equal_score G (weigh ∘ g) 10 := by
  intro x y z t
  have h := sum_eq (named a t (fun i => weigh i * weigh i))
  let d := weigh (record g (gap x y z))
  change weigh (g x) * weigh (g x) + (weigh (g y) * weigh (g y) +
    (weigh (g z) * weigh (g z) + (d * d + 0))) = 10 at h
  simp only [score,Function.comp_apply,← centered a t]
  unfold d at h
  omega

theorem distinct (a : Proper G.edge g) (t : tri G x y z) :
    (page (extend (weigh ∘ g)) x y z).Nodup := by
  have j := (named a t weigh).nodup_iff.mpr (by simp [palette,weigh])
  simp only [page, Function.comp_apply, extend, vertex, gap,← centered a t]
  exact j

end Xinghan.Joint.Moments
