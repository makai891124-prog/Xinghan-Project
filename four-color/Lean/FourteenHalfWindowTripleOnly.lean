import FourteenHalfWindowUnique

/-! 观测中心在 AB 的五层。若其中只发生一层分歧，邻点的半数 D 窗口只能跨在这一层两侧。 -/

namespace Xinghan.Joint.HalfWindow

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

theorem starts (a : table G Y N A) (r : alternating A N x)
    (h : hole A N x y i₀) (k : half A N y j₀ cD) : j₀+1 = i₀ := by
  obtain ⟨u,b,d⟩ := following a k
  rcases r j₀ with ⟨m,_⟩|⟨_,m⟩
  · have t := (h _).mp ⟨m,u⟩
    have p := (h _).mp ⟨(NearSplit.again a r _).mp m,d⟩
    have q := congrArg Fin.val (t.trans p.symm)
    rw [Fin.val_add] at q
    change j₀.val = (j₀.val+2)%10 at q
    omega
  exact (h _).mp ⟨m,b⟩

theorem startB (a : table G Y N A) (r : alternating A N x)
    (h : hole A N x y i₀) (g : regular A N y) : half A N y i₀ cB := by
  have t := ((h i₀).mpr rfl).2
  obtain ⟨j,k,_⟩ := covered a g t
  have f := starts a r h k
  unfold half at k ⊢
  rw [← f,← a.start]
  exact k

theorem event (a : table G Y N A) (r : alternating A N x)
    (h : hole A N x y i₀) (g : regular A N y) (i : Time) :
    splitAt A N i y ↔ i + 1 = i₀ ∨ i = i₀ ∨ i = i₀+1 := by
  constructor
  · intro t
    obtain ⟨j,k,z⟩ := covered a g t
    have f := starts a r h k
    rcases z with e|e|e
    · exact Or.inl (e.symm ▸ f)
    · exact .inr (.inl (e.trans f))
    rw [← f,Ten.two_ticks]
    exact .inr (.inr e)
  obtain ⟨j,rfl⟩ := SoloClock.prev i₀
  have f := startB a r h g
  unfold half at f
  rw [← a.start] at f
  obtain ⟨u,b,d⟩ := following (i₀ := j) (y := y) a f
  rintro (e|e|e)
  · have k := congrArg Fin.val e
    simp only [Fin.val_add] at k
    rw [show i = j from by apply Fin.ext; omega]
    exact u
  · rw [e]; exact b
  rw [e,Ten.two_ticks]
  exact d

end Xinghan.Joint.HalfWindow
