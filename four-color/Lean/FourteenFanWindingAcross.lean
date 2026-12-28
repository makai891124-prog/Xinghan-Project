import FourteenFanWindingRadial

/-! 每个被选中的面只剩一条对边。保留符号和重数。 -/

namespace Xinghan.Joint.FanWinding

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

open Xinghan.Fixed (Wheel pos)
open Xinghan.Shadow (atSeat next)
open Xinghan.Ten (Time Stamp outer recent Sparse Pair Triangle winding integer_lift)
open Xinghan.Flux (surface_iff)
open SquareTurn (compatible)
open Chambers (tri)
open TwinField (patch)
open TwinNumbers (beyond)
open OuterKernel (trace)
open RimPhase (state fringe phase roll tick track rooted)
open PhaseSteps (code wheel onward five_tick)
open SignedSum (acc mark change exchange marked)
open PhaseMass (mass)
open Xinghan.Fixed (switchCube cube_nodup)
variable {p q r t : V → Bool} {Z : Seat → V} {ρ τ : Seat → Bool}
  {i₁ i₂ : Seat} {i₀ j₀ : Time} {c₁ c₂ : Color} {N : Int}
  {A : Time → V → Color → Int} {f : Face V}

open PulseField (cA cB cC cD table quiet splitAt)
variable {B C : (V → Bool) → (V → Bool) → Prop} {X : Type} {s₀ : List X}
  {F H₀ : X → Int} {R : (V → Bool) → (V → Bool) → Int}

open PulseMass (count cell live)
open Xinghan.Fixed (turn)
open Xinghan.Shadow (back redo undo)

open PulseField (heavy)
open EqualEvents (forked)
open SoloClock (ab cd alternating)
open Xinghan.Ten (dial dial_one)
variable {i₃ i₄ j₁ j₂ : Time} {F P Q : Time → Int} {c₃ : Color}

open NearSplit (regular skips hits other)
open TenSlices (grid)

open HalfWindow (half hole frequency)

open TightSlots (tightAt)
open PulseField (turnSum)
open Area (add_faces)
variable {S : V → Prop}

theorem opposite (a : table G Y N A) (m : cluster G A N S) (t : tri G x y z) :
    (hit S x y z ∧ (across A N S x y z = 3 ∨ across A N S x y z = -3)) ∨
    (¬hit S x y z ∧ across A N S x y z = 0) := by
  by_cases u : S x
  · have v := free a m t.1 u
    have w := free a m (G.symm t.2.2) u
    refine .inl ⟨.inl u,?_⟩
    have p := three a (m x u) t
    simp [across,piece,hit,radial,turnSum,around3,u,v,w]
    omega
  by_cases v : S y
  · have w := free a m t.2.1 v
    refine .inl ⟨.inr (.inl v),?_⟩
    have p := three a (m y v) t.roll
    simp [across,piece,hit,radial,turnSum,around3,u,v,w]
    omega
  by_cases w : S z
  · refine .inl ⟨.inr (.inr w),?_⟩
    have p := three a (m z w) t.roll.roll
    simp [across,piece,hit,radial,turnSum,around3,u,v,w]
    omega
  exact .inr (by simp [across,piece,hit,radial,around3,u,v,w])

noncomputable def size (fs : List (Face V)) (S : V → Prop) :=
  MirrorFace.mass fs (hit S)

noncomputable def forward (fs : List (Face V)) (A : Time → V → Color → Int)
    (N : Int) (S : V → Prop) :=
  MirrorFace.mass fs (fun x y z => across A N S x y z = 3)

theorem sweep (a : table G Y N A) (m : cluster G A N S)
    (h : ∀ f ∈ fs, tri G f.1 f.2.1 f.2.2) :
    add_faces fs (across A N S) = 3 * (2 * forward fs A N S - size fs S) ∧
    0 ≤ forward fs A N S ∧ forward fs A N S ≤ size fs S := by
  induction fs with
  | nil => exact ⟨rfl,Int.le_refl _,Int.le_refl _⟩
  | cons f fs ih =>
    obtain ⟨x,y,z⟩ := f
    specialize ih fun g u => h g (List.mem_cons_of_mem _ u)
    have t : tri G x y z := h _ List.mem_cons_self
    simp only [forward,size,MirrorFace.mass,add_faces,List.map_cons,List.sum_cons,mark] at ih ⊢
    rcases opposite a m t with ⟨b,g|g⟩|⟨b,g⟩ <;> simp [b,g] <;> omega

end Xinghan.Joint.FanWinding
