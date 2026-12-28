import FourteenTenSlicesResult

/-! 从原来的有向三角面表选择实际第三点。固定一组可实现的方向后，可以把支撑外的两份报告一同补零。 -/

namespace Xinghan.Joint.InsideSplit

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

theorem choose (m : Surface G.edge Y fs) : ∃ Z, fringe G Y Z := by
  have h (i) : ∃ z, tri G (Y i) (Y (next i)) z := by
    obtain ⟨E,t⟩ := m.2
    have e : (Y i,Y (next i)) ∈ border Y := by cases i <;> simp [border,next]
    have k : (Y i,Y (next i)) ∈ fs.flatMap sides :=
      t.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ e))
    obtain ⟨z,g⟩ := Gauge.side_hit k
    exact ⟨z,Gauge.tri_edges m.1 g⟩
  exact ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩

noncomputable def close (l : List V) (p : V → Bool) (x : V) :=
  if x ∈ l then p x else false

theorem small (l : List V) (p : V → Bool) : close l p ∈ switchCube l :=
  member.mpr fun _ e => by simp [close,e]

theorem fixed (n : Supports (cut G v) l) (w : Wheel G v Y)
    (p : V → Bool) : trace Y (close l p) = trace Y p := by
  funext i
  simp [trace,close,TwinNumbers.inside n w i]

theorem preserve (n : Supports G l) (a : fringe G Y Z)
    (p q : V → Bool) : phase Z (close l p) (close l q) = phase Z p q := by
  have k (i) := (n.2 _ _ (a i).2.2).1
  funext i
  cases i <;> simp [phase,close,k]

theorem available (n : Supports (cut G v) l) (w : Wheel G v Y)
    (a : fringe (cut G v) Y Z) (e : PhaseSteps.feasible (cut G v) Y Z ρ) :
    0 < mass (cut G v) l Y Z ρ := by
  obtain ⟨p,q,b,rfl⟩ := e
  refine (PulseMass.positive _ _ _ _ _).mpr ⟨_,small l p,_,small l q,
    ⟨(fixed n w p).trans b.left,(fixed n w q).trans b.right,?_⟩,preserve n a p q⟩
  intro x y t
  obtain ⟨i,j⟩ := n.2 _ _ t
  simpa [SquareTurn.apart,close,i,j] using b.ok x y t

theorem start (m : Completion.scene G s v Y fs) (a : fringe (cut G v) Y Z) :
    ∃ ρ, 0 < mass (cut G v) (s.erase v) Y Z ρ := by
  obtain ⟨p,q,u,b,k⟩ := LongChain.source m
  exact ⟨_,available (cut_support m.supp) m.wheel a ⟨p,q,⟨u,b,k⟩,rfl⟩⟩

end Xinghan.Joint.InsideSplit
