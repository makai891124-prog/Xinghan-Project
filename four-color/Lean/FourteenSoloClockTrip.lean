import FourteenSoloClockPattern

/-! 反向构造。每遇一次 CD 对半，在同点换一次方向，然后沿两条传递边退两层，共三条事件边。 -/

namespace Xinghan.Joint.SoloClock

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

open EqualEvents (Event spot tie link clash carry changeBit forked)
variable {u₁ w₁ z₁ : Event V} {ψ : Event V → Int} {es : List (Edge (Event V))}

variable {K : (V → Bool) → (V → Bool) → Prop} {η : Seat → Bool}

open SharedTruth (date happens sample spread Chain nextDay)
variable {T : Chain V} {n₀ m₀ : Nat}

open TimeTrace (lag)
variable {s₁ : List (Edge (Event V))} {α : Int}

open EventBudget (flux crossing stays)
variable {i₄ : Time}

open Xinghan.Ten (dial dial_one)
open PulseLoop (windingCycle)

theorem solo (a : table G Y (mass G l Y Z ρ) (grid G l Y Z ρ))
    (h : windingCycle G l Y Z ρ u₁ es α) (k : stays x es) :
    α % 2 = 1 ∧ dial (gate (grid G l Y Z ρ) (mass G l Y Z ρ) x) = 5 ∧
    alternating (grid G l Y Z ρ) (mass G l Y Z ρ) x := by
  have h₀ := odd a h.circuit h.total k
  have b := exact _ h₀.2 (cover a h k) (cap a x)
  exact ⟨h₀.1,b.1,pattern a b.2⟩

def start (x : V) (i : Time) := spot i x cD

def triple (x : V) (i : Time) : List (Edge (Event V)) :=
  [(start x (i+2),spot (i+2) x cC),(spot (i+2) x cC,spot (i+1) x cB),
    (spot (i+1) x cB,start x i)]

theorem trip (r : alternating A N x) (n : 0 < N) (G : Graph V) (i : Time) (t : cd A N x i) :
    cd A N x (i+2) ∧
    Travel (link G A N) (start x (i+2)) (start x i) (triple x i) := by
  have u : ab A N x (i+1) := by
    rcases r i with ⟨k,_⟩|⟨_,k⟩
    · have a := k.2.1
      have b := t.2.1
      omega
    exact k
  have w : cd A N x (i+2) := by
    rw [← Ten.two_ticks]
    rcases r (i+1) with ⟨_,k⟩|⟨k,_⟩
    · exact k
    have a := u.2.1
    have b := k.2.1
    omega
  have p : carry (spot (i+1) x cB) (spot (i+2) x cC) :=
    ⟨(Ten.two_ticks i).symm,rfl,.inr ⟨rfl,rfl⟩⟩
  have z : carry (start x i) (spot (i+1) x cB) := ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  exact ⟨w,.next ⟨w.2.2.2,w.2.2.1,.inl ⟨rfl,.inl ⟨rfl,by change cD ≠ cC; decide⟩⟩⟩
    (.next ⟨w.2.2.1,u.2.1,.inr (.inr p)⟩
    (.next ⟨u.2.1,t.2.2.2,.inr (.inr z)⟩ (.here _)))⟩

theorem cost (x : V) (i : Time) : lineSum changeBit (triple x i) = 1 := by
  have k : i+2 ≠ i+1 := by rw [← Ten.two_ticks]; exact Ne.symm (EqualEvents.diff _)
  simp [triple,changeBit,start,spot,k,Ne.symm (EqualEvents.diff i),lineSum]

end Xinghan.Joint.SoloClock
