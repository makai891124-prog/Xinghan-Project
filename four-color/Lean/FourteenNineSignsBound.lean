import FourteenNineSignsModel

/-! 只用乙的五个正面，先迫使 T 到 P 为一，再迫使另外三个圈边读数非负。 -/

namespace Xinghan.Joint.NineSigns

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream


open Xinghan.Joint.ExchangeDisk
open Xinghan.Joint.ExchangeDisk.Point
open Xinghan.Joint.Completion (tones)
open Xinghan.Joint.CommonEdge (fromPanel)
open Xinghan.Joint.BinaryRows (row row_at)
open Xinghan.Joint.SquareStep (feeds narrow label small centered)
open Xinghan.Joint.FrozenRoutes (code)
variable {g : Point → Color} {F : Point → Point → Int}

structure five (F : Point → Point → Int) : Prop where
  bound : ∀ x y, disk.edge x y → small (F x y)
  rev : F T V = -F V T
  left : row F (T,P,V) = 2
  right : row F (T,V,W) = 2
  east : row F (P,Q,U) = 2
  north : row F (Q,R,S) = 2
  west : row F (I,S,T) = 2

theorem extract (a : Proper disk.edge g) (r : same (initial true) g) : five (fromPanel g) := by
  have h : Proper disk.edge (Prod.swap ∘ g) := fun _ _ e u => a _ _ e (congrArg Prod.swap u)
  have b : ∀ x y, disk.edge x y → small (fromPanel g x y) := by
    intro x y e
    have t := SquareStep.separated h e
    unfold small fromPanel centered
    omega
  have t := b T V ⟨.inl .eTV,by simp⟩
  refine ⟨b,?_,?_,?_,?_,?_,?_⟩
  · unfold small fromPanel centered at *
    omega
  all_goals rw [← r _ (by simp [cells])]; rfl

theorem forced (a : five F) : F T P = 1 ∧ 0 ≤ F P Q ∧ 0 ≤ F S Q ∧ 0 ≤ F S T := by
  have l := a.bound T P ⟨.inl .eTP,by simp⟩
  have m := a.bound P V ⟨.inr .eVP,by simp⟩
  have n := a.bound V W ⟨.inr .eWV,by simp⟩
  have o := a.bound W T ⟨.inr .eTW,by simp⟩
  have p := a.bound Q U ⟨.inl .eQU,by simp⟩
  have q := a.bound U P ⟨.inl .eUP,by simp⟩
  have r := a.bound Q R ⟨.inl .eQR,by simp⟩
  have s := a.bound R S ⟨.inl .eRS,by simp⟩
  have u := a.bound I S ⟨.inr .eSI,by simp⟩
  have w := a.bound T I ⟨.inl .eTI,by simp⟩
  obtain ⟨_,v,i,j,h,k,b⟩ := a
  rw [row_at] at i j h k b
  unfold small at *
  omega

theorem forbidden (a : five F) (i : Seat) : ¬feeds rim i F := by
  intro n
  have h := (forced a).1
  have e := a.north
  rw [row_at] at e
  have t := a.bound S Q ⟨.inl .eSQ,by simp⟩
  unfold small at t
  have p := n .t
  have q := n .q
  have r := n .r
  cases i <;> simp [rim,Shadow.next,SquareStep.port] at p q r <;> omega

end Xinghan.Joint.NineSigns
