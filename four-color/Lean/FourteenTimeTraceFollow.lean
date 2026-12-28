import FourteenTimeTraceLag

/-! 在同一条展开轨道上追踪事件的真值。横边互反，纵边相等。整条路的终点按有符号总时差取样。 -/

namespace Xinghan.Joint.TimeTrace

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

noncomputable def truth (T : Chain V) (i : Nat) (u : Event V) :=
  mark (happens (T i).1 (T i).2 u)

theorem step (k : spread G l Y Z ρ T)
    (z : ∀ i, TenSlices.size G l Y Z ρ i = N)
    (e : link G (grid G l Y Z ρ) N u₁ w₁) (i : u₁.day = date n₀)
    (d : (m₀ : Int) = n₀ + lag u₁ w₁) :
    (truth T n₀ u₁ + changeBit u₁ w₁) % 2 = truth T m₀ w₁ % 2 := by
  rcases e.2.2 with h|h|h
  · rw [(same h).1] at d
    have a := k.valid n₀
    rw [← i] at a
    have f := SharedTruth.horizontal a h e.1 e.2.1 (z _)
    rw [show m₀ = n₀ from by omega,(same h).2]
    by_cases u : happens (T n₀).1 (T n₀).2 w₁ <;> simp [truth,mark,f,u]
  · rw [(minus h).1] at d
    rw [show n₀ = m₀ + 1 from by omega,(minus h).2,truth,truth,k.same]
    rw [SharedTruth.vertical h (k.progress m₀),Int.add_zero]
  rw [(plus h).1] at d
  rw [show m₀ = n₀ + 1 from by omega,(plus h).2,truth,truth,k.same]
  rw [SharedTruth.vertical h (k.progress n₀),Int.add_zero]

theorem follow (k : spread G l Y Z ρ T) (z : ∀ i, TenSlices.size G l Y Z ρ i = N)
    (h : Travel (link G (grid G l Y Z ρ) N) u₁ w₁ es)
    (i : u₁.day = date n₀) (e : es.length ≤ n₀) :
    ∃ m : Nat, (m : Int) = n₀ + lineSum lag es ∧ w₁.day = date m ∧
      (truth T n₀ u₁ + lineSum changeBit es) % 2 = truth T m w₁ % 2 := by
  induction h generalizing n₀ with
  | here u => exact ⟨n₀,by simp [lineSum],i,by simp [lineSum]⟩
  | @next u w v t lnk _ ih =>
    have g := oneStep u w
    rw [List.length_cons] at e
    let j := ((n₀ : Int) + lag u w).toNat
    have d : (j : Int) = n₀ + lag u w := by unfold j; omega
    have b := atEnd lnk i d
    have p := step k z lnk i d
    obtain ⟨m,a,h,q⟩ := ih b (by omega)
    exact ⟨m,by rw [line_cons]; omega,h,by rw [line_cons]; omega⟩

end Xinghan.Joint.TimeTrace
