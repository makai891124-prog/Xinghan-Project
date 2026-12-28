import FourteenSectionPlaneBits

/-! 同为过原点的二维平面，原始整数法向量的奇偶决定每层新增一位还是两位。 -/

namespace Xinghan.Joint.SectionPlane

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

open Xinghan.Joint.Gauge (parity)
variable {α β γ δ ι κ : Int} {q r n : Nat} {c₁ c₂ : Color}
open Xinghan.Joint.Lattice (Point norm drop push read tetra origin level peel plots)
variable {P Q : Point} {D E : List Bool}
open Xinghan.Joint.Scales (Names admissible width uses)
variable {N A B H₁ : Point}
variable {L : Type}

theorem big (G : Graph V) (D : List Bool) (h : all_odd N) :
    fits G N D ↔ uses G (4^width D) := by
  constructor
  · rintro ⟨p,_,k⟩
    exact (Scales.exact G D).mp ⟨p,k⟩
  rintro ⟨c,k⟩
  obtain ⟨f,t⟩ := four h
  let u x := Scales.nameOf (width D) (c x)
  refine ⟨fun x => pack f D (u x),fun _ => stays t _ _,fun x y e => builds t D ?_⟩
  intro i
  apply k _ _ e
  exact (Scales.back_number _ _).symm.trans
    ((congrArg (Scales.numberOf _) i).trans (Scales.back_number _ _))

theorem thin (G : Graph V) (D : List Bool) (m : normal N) (h : ¬all_odd N) :
    fits G N D ↔ uses G (2^width D) := by
  constructor
  · rintro ⟨p,j,k⟩
    refine ⟨fun x => rank _ (bits N D (p x)),fun x y e i => ?_⟩
    have t := congrArg (unrank (width D)) i
    rw [back,back] at t
    exact low_layer (k _ _ e) ((j x).trans (j y).symm) m h t
  rintro ⟨c,k⟩
  obtain ⟨f,t⟩ := two m
  let u x := unrank (width D) (c x)
  refine ⟨fun x => pack f D (u x),fun _ => stays t _ _,fun x y e => builds t D ?_⟩
  intro i
  apply k _ _ e
  exact (number _ _).symm.trans ((congrArg (rank _) i).trans (number _ _))

noncomputable def capacity (N : Point) (D : List Bool) : Nat :=
  if all_odd N then 4^width D else 2^width D

theorem exact (G : Graph V) (D : List Bool) (m : normal N) :
    fits G N D ↔ uses G (capacity N D) := by
  unfold capacity
  split
  · exact big G D ‹_›
  exact thin G D m ‹_›

theorem sharp (D : List Bool) (m : normal N) :
    fits (Scales.complete (capacity N D)) N D ∧
    ∀ n, uses (Scales.complete (capacity N D)) n → capacity N D ≤ n := by
  refine ⟨(exact _ _ m).mpr ?_,fun _ => Scales.lower⟩
  exact ⟨id,fun _ _ e => e⟩

theorem horizontal (G : Graph V) (D : List Bool) :
    fits G (0,0,1) D ↔ uses G (2^width D) :=
  thin G D (.inr (.inr rfl)) (fun h => by have j := h.1; exact absurd j (by simp))

theorem tilted (G : Graph V) (D : List Bool) :
    fits G (1,1,1) D ↔ uses G (4^width D) :=
  big G D ⟨rfl,rfl,rfl⟩

end Xinghan.Joint.SectionPlane
