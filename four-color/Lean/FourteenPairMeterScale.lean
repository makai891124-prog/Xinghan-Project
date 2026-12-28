import FourteenRootCurrentPath

/-! 单独标定任意一对相邻的簇。只在指定的两簇之间记一步，其余每条边的增量都为零。 -/

namespace Xinghan.Joint.PairMeter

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
open Xinghan.Joint.Area (reversed negative)
open Xinghan.Joint.Directed (path)
variable {L M N : V → Prop} {p q : V → Int}
open Xinghan.Joint.StripFlow
variable {K : V → Prop}

noncomputable def jump (L M : V → Prop) (x y : V) : Int :=
  if L x ∧ M y then 1 else if M x ∧ L y then -1 else 0

def scale (G : Graph V) (L M : V → Prop) (p : V → Int) :=
  ∀ x y, G.edge x y → p y - p x = jump L M x y

theorem flip (b : banks fs L M) (x y : V) : jump L M x y + jump L M y x = 0 := by
  have a := b.apart x
  unfold jump
  grind only

theorem step (b : banks fs L M) : flat fs 0 (jump L M) := by
  intro x y z f
  have i := b.cover _ _ _ f
  have j := b.cover _ _ _ (rotate f)
  have k := b.cover _ _ _ (rotate (rotate f))
  have u := b.apart x
  have v := b.apart y
  have w := b.apart z
  simp only [Int.zero_dvd,jump]
  unfold cross at *
  grind only

theorem build (m : sheet G v Y fs) (b : banks fs L M) :
    ∃ p, scale (cut G v) L M p := by
  obtain ⟨p,h⟩ := StripFlow.integral m 0 (jump L M)
    (fun x y _ => by simp [flip b]) (step b)
  refine ⟨p,fun x y e => ?_⟩
  obtain ⟨k,t⟩ := h x y e
  omega

theorem scale.off (c : scale G L M p) (e : G.edge x y) (u : ¬cross L M x y) :
    p x = p y := by
  have h := c _ _ e
  unfold jump at h
  unfold cross at u
  grind only

theorem scale.up (c : scale G L M p) (e : G.edge x y) (a : L x) (d : M y) :
    p y - p x = 1 := by
  rw [c _ _ e]
  simp [jump,a,d]

theorem scale.cut (c : scale G L M p) (e : G.edge x y) (a : L x) (d : M y)
    (r : Walk G.edge N x y) : ∃ u w, G.edge u w ∧ N u ∧ N w ∧ cross L M u w := by
  apply Classical.byContradiction
  intro h
  have const {i j} (t : Walk G.edge N i j) : p i = p j := by
    induction t with
    | start => rfl
    | @step i j s k e ih =>
      have n := k.elim id (fun l => G.symm l)
      exact ih.trans (c.off n (fun b => h ⟨i,j,n,s.ends,e,b⟩))
  have u := c.up e a d
  rw [const r] at u
  omega

end Xinghan.Joint.PairMeter
