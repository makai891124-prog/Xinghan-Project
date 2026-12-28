import FourteenUnitCutsStep

/-! 只用整系数、容斥和逐边归纳，把所有区域的上界同时还原成一份取值在负一到一之间的整数边表。 -/

namespace Xinghan.Joint.UnitCuts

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
open Xinghan.Joint.StripFlow (sheet)
open Xinghan.Joint.OddFlow (insideList)
open Xinghan.Joint.BinaryRows (row row_at)
open Xinghan.Joint.Relative (one)
open Xinghan.Joint.Repaint (first second)
open Xinghan.Joint.OneSeat (single)
variable {g : V → Color} {μ h : V → Bool} {p : V → Int}
  {α β γ δ : Int} {i₁ i₂ : Seat}
open Xinghan.Joint.SquareStep (small double narrow feeds)
variable {A B : V → V → Prop} {F : (V → V → Prop) → Prop}
  {b₁ b₂ : (V → V → Prop) → Int}

noncomputable def send (A : V → V → Prop) (W : V → V → Int) (x y : V) :=
  W x y * sign A x y

def bounded (D : List (Edge V)) (W : V → V → Int) :=
  ∀ x y, (x,y) ∈ D → small (W x y)

def fulfills (F : (V → V → Prop) → Prop) (D : List (Edge V)) (b : (V → V → Prop) → Int)
    (W : V → V → Int) :=
  bounded D W ∧ ∀ A, F A → b A = total D (send A W)

theorem limit (t : bounded D W) (A : V → V → Prop) :
    total D (send A W) ≤ capacity D A := by
  induction D with
  | nil => exact Int.le_refl _
  | cons e D ih =>
    obtain ⟨x,y⟩ := e
    have a := t _ _ List.mem_cons_self
    have r := ih (fun _ _ i => t _ _ (List.mem_cons_of_mem _ i))
    have l : send A W x y ≤ toll A x y := by
      unfold small at a
      unfold send sign hit toll
      grind only
    rw [total_cons,cap_cons]
    omega

theorem enough (d : domain F) (h : regular F b₁) (u : fits F D b₁) (n : D.Nodup) :
    ∃ W, fulfills F D b₁ W := by
  induction D generalizing b₁ with
  | nil =>
    refine ⟨fun _ _ => 0,fun _ _ _ => by change small 0; unfold small; omega,?_⟩
    intro A a
    have p : b₁ A ≤ 0 := u _ a
    have q : b₁ (other A) ≤ 0 := u _ (d.flip _ a)
    rw [h.rev _ a] at q
    change b₁ A = 0
    omega
  | cons e D ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨k,c,t⟩ := step d h u
    obtain ⟨W,l,r⟩ := ih (adjust h x y k) t (List.nodup_cons.mp n).2
    let U (i j : V) := if (i,j) = (x,y) then k else W i j
    have eq (i j : V) (p : (i,j) ∈ D) : U i j = W i j := by
      have z : (i,j) ≠ (x,y) := fun m => (List.nodup_cons.mp n).1 (m ▸ p)
      simp only [U,ite_eq_right z]
    refine ⟨U,?_,?_⟩
    · intro i j p
      rcases List.mem_cons.mp p with f|f
      · simpa only [U,ite_eq_left f] using c
      rw [eq _ _ f]
      exact l _ _ f
    intro A a
    have m : total D (send A U) = total D (send A W) := by
      unfold total
      apply congrArg List.sum
      apply List.map_congr_left
      rintro ⟨i,j⟩ p
      simp only [send,eq i j p]
    have z : send A U x y = k * sign A x y := by simp [send,U]
    rw [total_cons,m,z,← r _ a]
    unfold take
    omega

theorem criterion (d : domain F) (h : regular F b₁) (n : D.Nodup) :
    fits F D b₁ ↔ ∃ W, fulfills F D b₁ W := by
  refine ⟨fun u => enough d h u n,?_⟩
  rintro ⟨W,t,p⟩ A a
  rw [p A a]
  exact limit t A

end Xinghan.Joint.UnitCuts
