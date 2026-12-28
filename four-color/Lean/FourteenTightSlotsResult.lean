import FourteenTightSlotsCircle

/-! 以缺口为时间原点，邻点的严格多数时刻集是一个长对。其模五高度比缺口多四。 -/

namespace Xinghan.Joint.TightSlots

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

theorem read (a : table G Y N A) (r : alternating A N x) (e : G.edge x y)
    (h : hole A N x y i₀) (F : Time → Int) :
    Ten.mass (heavy A N y) F = F (i₀+2) + F (i₀+2+2+2) :=
  Ten.mass_two _ (Ne.symm (unequal _).2.2.2) (label a r e h)

theorem long (a : table G Y N A) (r : alternating A N x) (e : G.edge x y)
    (h : hole A N x y i₀) : Ten.Long (heavy A N y) := by
  have t := two a r e h
  refine ⟨?_,i₀+2,t.1,?_⟩
  · rw [Ten.size,read a r e h]
    rfl
  have k : i₀+2+4 = i₀+2+2+2 := by
    simp only [Fin.ext_iff,Fin.val_add,show ((2 : Time).val) = 2 from rfl,show ((4 : Time).val) = 4 from rfl]
    omega
  rw [k]
  exact t.2

theorem height (a : table G Y N A) (r : alternating A N x) (e : G.edge x y)
    (h : hole A N x y i₀) : (Ten.height (heavy A N y) - ((i₀.val : Int) + 4)) % 5 = 0 := by
  rw [Ten.height, (long a r e h).1,read a r e h]
  simp [TenLocal.center,TenLocal.norm,Fin.val_add]
  omega

theorem slope (a : table G Y N A) (r : alternating A N x)
    (b : G.edge x y) (c : G.edge x z)
    (h : hole A N x y i₀) (k : hole A N x z (i₀+2)) :
    winding (heavy A N y) (heavy A N z) = -3 := by
  have u := height a r b h
  have v := height a r c k
  rw [Fin.val_add,show ((2 : Time).val) = 2 from rfl] at v
  have t : TenLocal.norm (Ten.height (heavy A N z) - Ten.height (heavy A N y)) = 2 := by
    unfold TenLocal.norm
    omega
  rw [winding,TenLocal.weight,ite_eq_left ⟨long a r b h,long a r c k,t⟩]

theorem magnitude (a : table G Y N A) (r : alternating A N x)
    (h : tightAt G A N x y) (k : tightAt G A N x z) (e : G.edge y z) :
    winding (heavy A N y) (heavy A N z) = 3 ∨ winding (heavy A N y) (heavy A N z) = -3 := by
  obtain ⟨i,f⟩ := pick a r h
  obtain ⟨j,g⟩ := pick a r k
  rcases adjacent a r h.1 k.1 e f g with z|z
  · subst j
    exact .inr (slope a r h.1 k.1 f g)
  subst i
  rw [integer_lift.skew,slope a r k.1 h.1 g f]
  exact .inl rfl

end Xinghan.Joint.TightSlots
