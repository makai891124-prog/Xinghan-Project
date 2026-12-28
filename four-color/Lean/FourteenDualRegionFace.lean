import FourteenDualBandsLocate

/-! 在 P 的未接回分量周围取面。所选面的边界在所有 P 点都消失。 -/

namespace Xinghan.Joint.DualRegion

open Classical
open Xinghan.Reduction
open Xinghan.Shadow (Seat)
open Xinghan.Boundary (Color)
open Xinghan.Ten (Time Face)
open Xinghan.Kempe (Walk Two Link paint paint_in paint_out flip swap_proper component_closed)
open Xinghan.Fixed (Wheel switchCube)
open PulseField (cA cB cC cD table)
open RimPhase (state fringe phase)
open TenSlices (frame grid signs)
open SharedTruth (sample)
open IndependentFields (member)
open Chambers (tri)
open SoloClock (ab cd alternating)
open JointSlots (frame3)
open DiamondRead (pair pattern restricted same3)

variable {V : Type} {G : Graph V} {x y z u w v a b c : V} {l s : List V}
  {p q r t : V → Bool} {Y Z : Seat → V} {ρ τ : Seat → Bool} {i j : Time}
  {α β γ : Color} {f g : V → Color} {N : Int} {fs : List (Face V)}

open Xinghan.Ten (Edge sides border)
open Xinghan.Joint.Stream (flow out total flow_skew)
open Eliminate (circulationOn)
open FaceWeight (weights quiet)
open TwinField (patch)
variable {D E : List (Edge V)} {T U : V → V → Int} {P Q : V → Prop}

open DualBands (supported rooted meets)
open Core (uses prune)
open Support (take belongs)
variable {t₀ : Face V}

def free (G : Graph V) (Y : Seat → V) (P : V → Prop) (x : V) :=
  P x ∧ ¬rooted G Y P x

def hit (P : V → Prop) (f : Face V) := P f.1 ∨ P f.2.1 ∨ P f.2.2

theorem center (e : uses t₀ x y) : hit (fun u => u = x) t₀ := by
  obtain ⟨a,b,c⟩ := t₀
  simp [uses,sides] at e
  unfold hit
  grind only

theorem incident (h : P x) (e : uses t₀ x y) : hit P t₀ := by
  have t := center e
  unfold hit at *
  grind only

theorem next (e : G.edge x y) (h : P y) (b : rooted G Y P x) : rooted G Y P y := by
  obtain ⟨i,u⟩ := b
  exact ⟨i,reverse_walk ((reverse_walk u).step (.inl e) h)⟩

theorem exclude (e : tri G x y z) (b : rooted G Y P x) :
    ¬hit (free G Y P) (x,y,z) := by
  rintro (k|k|k)
  · exact k.2 b
  · exact k.2 (next e.1 k.1 b)
  exact k.2 (next (G.symm e.2.2) k.1 b)

theorem no_side (m : Completion.scene G s v Y fs)
    (r : rooted (cut G v) Y P x) (j : t₀ ∈ fs) (h : hit (free (cut G v) Y P) t₀) :
    ¬uses t₀ x y := by
  intro e
  obtain ⟨a,b,c⟩ := t₀
  have t : tri (cut G v) a b c := m.shortest.1.1 _ j
  have g := center e
  simp only [hit] at g
  rcases g with u|u|u
  · exact exclude t (show rooted (cut G v) Y P _ from u.symm ▸ r) h
  · exact exclude t.roll (show rooted (cut G v) Y P _ from u.symm ▸ r) (by unfold hit at *; grind only)
  exact exclude t.roll.roll (show rooted (cut G v) Y P _ from u.symm ▸ r) (by unfold hit at *; grind only)

end Xinghan.Joint.DualRegion
