import FourteenPortPairsNeed

/-! 在能接收单位的圈边中，不能共同支付具有传递性。见证是两个索取一个单位的区域的交。 -/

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

theorem holds_meet :
    holds Y (meet A B) i₁ ↔ holds Y A i₁ ∧ holds Y B i₁ := Iff.rfl

theorem holds_join :
    holds Y (join A B) i₁ ↔ holds Y A i₁ ∨ holds Y B i₁ := Iff.rfl

theorem certificate (t : modest fs D Q) (a : active Y fs D Q i₁) (b : active Y fs D Q i₂) :
    ¬ pays Y fs D Q i₁ i₂ ↔ ∃ A, region fs A ∧ need fs D Q A = 1 ∧
      ¬holds Y A i₁ ∧ ¬holds Y A i₂ := by
  constructor
  · intro n
    unfold pays at n
    simp only [Classical.not_forall] at n
    obtain ⟨A,u,h⟩ := n
    have v := t _ u
    have l := a _ u
    have r := b _ u
    rw [read,read] at h
    exact ⟨A,u,by grind only⟩
  rintro ⟨A,u,h,i,j⟩ n
  have z := n _ u
  simp [read,i,j,h] at z

theorem trans (t : modest fs D Q)
    (a : active Y fs D Q i₁) (b : active Y fs D Q i₂) (c : active Y fs D Q i₃)
    (l : ¬pays Y fs D Q i₁ i₂) (r : ¬pays Y fs D Q i₂ i₃) : ¬pays Y fs D Q i₁ i₃ := by
  obtain ⟨A,f,u,p,q⟩ := (certificate t a b).mp l
  obtain ⟨B,g,v,j,k⟩ := (certificate t b c).mp r
  have h := (family fs).cap _ _ f g
  have y := (family fs).cup _ _ f g
  have x := super fs D Q A B
  have m := t _ h
  have n := t _ y
  have z : need fs D Q (join A B) ≠ 2 :=
    fun e => (holds_join.mp (b _ y e)).elim q j
  have w : need fs D Q (meet A B) ≠ 2 := fun e => p (holds_meet.mp (a _ h e)).1
  exact (certificate t a c).mpr ⟨_,h,by omega,fun e => p (holds_meet.mp e).1,
    fun e => k (holds_meet.mp e).2⟩

def same (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V)) (Q : Face V → Int)
    (i j : Seat) := i = j ∨ ¬pays Y fs D Q i j

theorem equivalence (Y : Seat → V) (t : modest fs D Q) :
    Equivalence (fun i j : {k // active Y fs D Q k} => same Y fs D Q i.val j.val) := by
  constructor
  · exact fun _ => .inl rfl
  · rintro _ _ (e|e)
    · exact .inl e.symm
    exact .inr (fun h => e (symm h))
  intro i j k p q
  rcases p with l|l
  · unfold same at *
    rw [l]
    exact q
  rcases q with r|r
  · unfold same
    rw [← r]
    exact .inr l
  exact .inr (trans t i.property j.property k.property l r)

end Xinghan.Joint.PortPairs
