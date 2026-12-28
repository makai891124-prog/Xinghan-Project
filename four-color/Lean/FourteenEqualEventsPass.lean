import FourteenEqualEventsChoice

/-! 相等的半数跨层一起选。若每格可定向，就可以把十层独立的局部选择重新接成一组合法十时刻颜色。 -/

namespace Xinghan.Joint.EqualEvents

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

open TenSlices (frame signs grid interior)
open IndependentFields (member)
open PulseField (peaks)

variable {R₀ : X → X → Prop} {W₀ : X → X → Int}
  {H₁ : Time → V → Color → Prop} {g : Time → V → Color}
  {i₃ : Time}

variable {u₁ w₁ z₁ : Event V} {ψ : Event V → Int} {es : List (Edge (Event V))}

theorem equal (a : table G Y N A) (e : carry u₁ w₁) :
    A u₁.day u₁.point u₁.tone = A w₁.day w₁.point w₁.tone := by
  rcases e with ⟨i,x,⟨p,q⟩|⟨p,q⟩⟩ <;> rw [i,x,p,q]
  · exact a.start _ _
  exact a.second _ _

theorem transfer (a : table G Y N A) (b : evenField G A N ψ) (e : carry u₁ w₁) :
    choose A N ψ u₁ ↔ choose A N ψ w₁ := by
  have u := equal a e
  by_cases h : tie A N u₁
  · have k : tie A N w₁ := by unfold tie; rw [← u]; exact h
    obtain ⟨m,t⟩ := b u₁ w₁ ⟨h,k,.inr (.inl e)⟩
    have f : u₁.day ≠ w₁.day := by rw [e.1]; exact diff _
    rw [changeBit,ite_eq_right f] at t
    have p : ψ u₁ % 2 = ψ w₁ % 2 := by omega
    simp [choose,u,h,k,p]
  have k : ¬tie A N w₁ := fun f => h (by unfold tie; rw [u]; exact f)
  simp [choose,u,h,k]

theorem atMost (a : table G Y N A) (b : evenField G A N ψ)
    (h : choose A N ψ (spot i₀ x c₁)) (k : choose A N ψ (spot i₀ x c₂)) : c₁ = c₂ :=
  Classical.byContradiction fun e => forbid (u₁ := spot i₀ x c₁) (w₁ := spot i₀ x c₂) a b ⟨rfl,.inl ⟨rfl,e⟩⟩ h k

theorem startAt (a : table G Y N A) (b : evenField G A N ψ)
    (h : ∀ i x, choose A N ψ (spot i x (g i x))) (i : Time) (x : V) (c : Color) :
    g i x = c ↔ choose A N ψ (spot i x c) :=
  ⟨fun e => e ▸ h i x,fun k => atMost a b (h _ _) k⟩

theorem rim (a : table G Y N A) (b : evenField G A N ψ)
    (h : ∀ i x, choose A N ψ (spot i x (g i x))) (i : Time) (j : Seat) :
    g i (Y j) = cD ↔ outer j i := by
  rw [startAt a b h]
  have t := a.pos
  simp only [choose,tie,spot,a.boundary]
  split <;> rename_i m <;> simp [m] <;> omega

theorem time (a : table G Y N A) (b : evenField G A N ψ)
    (h : ∀ i x, choose A N ψ (spot i x (g i x))) (i : Time) (x : V) :
    (g i x = cD ↔ g (i+1) x = cB) ∧ (g i x = cB ↔ g (i+1) x = cC) := by
  simp only [startAt a b h]
  exact ⟨transfer a b ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩,transfer a b ⟨rfl,rfl,.inr ⟨rfl,rfl⟩⟩⟩

end Xinghan.Joint.EqualEvents
