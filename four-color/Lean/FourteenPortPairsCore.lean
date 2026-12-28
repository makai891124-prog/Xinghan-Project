import FourteenPortPairsBill

/-! 索取两个单位的区域取交以后仍索取两个。只需把原表里出现的有向边逐一照看，就有共同的最小区域。 -/

namespace Xinghan.Joint.PortPairs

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
open Xinghan.Joint.UnitCuts
variable {Q : Face V → Int} {f : Face V} {P : V → V → Int}
open Xinghan.Joint.FaceCuts
open Xinghan.Joint.PortField (inlet admissible)
variable {i₃ i₄ o : Seat}

def full (fs : List (Face V)) (D : List (Edge V)) (Q : Face V → Int) (A : V → V → Prop) :=
  region fs A ∧ need fs D Q A = 2

def core (fs : List (Face V)) (D : List (Edge V)) (Q : Face V → Int) (A : V → V → Prop) :=
  full fs D Q A ∧ ∀ x y, (x,y) ∈ fs.flatMap sides → A x y →
    ∀ B, full fs D Q B → B x y

theorem all_toll (D : List (Edge V)) : capacity D allSides = 0 := by
  induction D with
  | nil => rfl
  | cons e D h =>
    obtain ⟨x,y⟩ := e
    rw [cap_cons,h]
    simp [toll,allSides]

theorem closed (t : modest fs D Q) (a : full fs D Q A) (b : full fs D Q B) :
    full fs D Q (meet A B) ∧ full fs D Q (join A B) := by
  have f := (family fs).cap _ _ a.1 b.1
  have g := (family fs).cup _ _ a.1 b.1
  have i := t _ f
  have j := t _ g
  have u := super fs D Q A B
  have k := a.2
  have l := b.2
  exact ⟨⟨f,by omega⟩,g,by omega⟩

theorem restrict (t : modest fs D Q) (h : normal fs Q) (E : List (Edge V)) :
    ∃ A, full fs D Q A ∧ ∀ x y, (x,y) ∈ E → A x y → ∀ B, full fs D Q B → B x y := by
  induction E with
  | nil =>
    refine ⟨allSides,⟨all_region _,?_⟩,fun _ _ e => (List.not_mem_nil e).elim⟩
    rw [need,all_toll,h.2]
    rfl
  | cons e E ih =>
    obtain ⟨x,y⟩ := e
    obtain ⟨A,a,f⟩ := ih
    by_cases n : ∀ B, full fs D Q B → B x y
    · refine ⟨A,a,?_⟩
      intro i j p r
      rcases List.mem_cons.mp p with p|p
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
        exact n
      exact f _ _ p r
    simp only [Classical.not_forall] at n
    obtain ⟨B,b,g⟩ := n
    refine ⟨meet A B,(closed t a b).1,?_⟩
    intro i j p r
    rcases List.mem_cons.mp p with p|p
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
      exact False.elim (g r.2)
    exact f _ _ p r.1

theorem smallest (t : modest fs D Q) (h : normal fs Q) : ∃ A, core fs D Q A :=
  restrict t h _

theorem trace (d : insideList Y fs D) (a : core fs D Q A) (i : Seat) :
    holds Y A i ↔ active Y fs D Q i := by
  have k : (Y i,Y (Shadow.next i)) ∈ border Y := by cases i <;> simp [border,Shadow.next]
  have p := d.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ k))
  exact ⟨fun u B b f => a.2 _ _ p u B ⟨b,f⟩,fun t => t _ a.1.1 a.1.2⟩

end Xinghan.Joint.PortPairs
