import ThirteenCoreCharge

/-! 若一条边两侧可能的第三点只有两个，沿这条边的总量就是两处局部净量之和。 -/

namespace Xinghan.Joint.Core

open Xinghan.Joint.Stream Pulse Shore Surgery
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

def registered (fs : List (Face V)) (a x y : V) :=
  CyclicFace fs a x y ∨ CyclicFace fs a y x

theorem registered.at_corner (m : registered fs a x y) (h : Surface G.edge Y fs) :
    corner G fs x y a :=
  m.elim (corner.of_face h) fun r => (corner.of_face h r).flip

def limited (fs : List (Face V)) (a b x y : V) :=
  ∀ i, registered fs i x y → i = a ∨ i = b

theorem two_slots (i j k : V) (ab : a ≠ b)
    (m : ((j = x ∧ k = y) ∨ (k = x ∧ j = y)) → i = a ∨ i = b) :
    unitEdge x y j k = slot a x y i j k + slot b x y i j k := by
  by_cases g : i = a
  · simp [slot,g,ab]
  by_cases h : i = b
  · simp [slot,h,Ne.symm ab]
  have f : ¬((j = x ∧ k = y) ∨ (k = x ∧ j = y)) :=
    fun p => (m p).elim g h
  simp [slot,g,h,unitEdge,unitOf,(not_or.mp f).1,(not_or.mp f).2]

theorem slot_sum (m : limited fs a b x y) (ab : a ≠ b) {i j k : V}
    (p : CyclicFace fs i j k) :
    unitEdge x y j k = slot a x y i j k + slot b x y i j k := by
  apply two_slots _ _ _ ab
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact m _ (.inl p)
  exact m _ (.inr p)

theorem sum_pair (m : limited fs a b x y) (ab : a ≠ b) :
    flow (fs.flatMap sides) x y = charge fs a x y + charge fs b x y := by
  induction fs with
  | nil => rfl
  | cons t fs ih =>
    obtain ⟨i,j,k⟩ := t
    have p : CyclicFace ((i,j,k) :: fs) i j k := .inl List.mem_cons_self
    have r : limited fs a b x y := fun t h => m _ (by
      simp only [registered,CyclicFace,List.mem_cons] at *
      grind only)
    have q := ih r
    unfold flow at q ⊢
    rw [List.flatMap_cons,total_append,q,charge_cons,charge_cons]
    simp only [sides,total_cons,slot_sum m ab p,slot_sum m ab (cyclic_next p),
      slot_sum m ab (cyclic_next (cyclic_next p))]
    have : total ([] : List (Edge V)) (unitEdge x y) = 0 := rfl
    omega

theorem balance_pair (q : Surface G.edge Y fs) (m : limited fs a b x y) (ab : a ≠ b) :
    charge fs a x y + charge fs b x y = flow (border Y) x y :=
  (sum_pair m ab).symm.trans (side_sum q (unit_skew x y))
end Xinghan.Joint.Core
