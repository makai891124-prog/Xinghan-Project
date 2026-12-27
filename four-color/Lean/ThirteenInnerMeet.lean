import ThirteenInnerWays

/-! 两个分量交叠，但共同顶点不足以让两条路从头到尾重合。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)

variable {θ : Bool}


variable {k : K G v x l c} {y : Joined V} {ts : List (Joined V)}

variable {m : K G v x l c'} {β γ : Bool}


variable (run : AdRun P Q j p₀ q₀)


theorem AdRun.parity_edge (η : Bits G v x l c') (e : (cut G v).edge a b)
    (x₁ : (P.frame a).ad) (x₂ : (P.frame b).ad)
    (y₁ : (Q.frame a).bc) (y₂ : (Q.frame b).bc) :
    run.parityAt η a ↔ run.parityAt η b := by
  have h := P.ad_two (P.frame_ad.mp x₁) (run.ι η)
  have k := P.ad_two (P.frame_ad.mp x₂) (run.ι η)
  have l := Q.bc_two (Q.frame_bc.mp y₁) η
  have m := Q.bc_two (Q.frame_bc.mp y₂) η
  have r := (P.space_spec.mp (P.start_mem (run.ι η))).1.1 _ _ e
  have s := (Q.space_spec.mp (Q.start_mem η)).1.1 _ _ e
  unfold parityAt
  grind only

theorem AdRun.parity_walk (η : Bits G v x l c') {U : V → Prop}
    (path : Walk (cut G v).edge U a b)
    (p : ∀ u, U u → (P.frame u).ad) (q : ∀ u, U u → (Q.frame u).bc) :
    run.parityAt η a ↔ run.parityAt η b := by
  induction path with
  | start => exact Iff.rfl
  | step w e m ih =>
    exact ih.trans (run.parity_edge η (Reduction.undirect e) (p _ w.ends)
      (p _ m) (q _ w.ends) (q _ m))

def Panel.crossGap (P : Panel G v x l f c) (Q : Panel G v x l f c') (d w : V) :=
  ∀ U : V → Prop, Walk (cut G v).edge U d w →
    ((∀ z, U z → (P.frame z).ad) → ∃ z, U z ∧ (Q.frame z).ad) ∧
    ((∀ z, U z → (Q.frame z).bc) → ∃ z, U z ∧ (P.frame z).bc)

include run in
theorem AdRun.cross_gap (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (one : P.innerFace Q j k fs a b d) (two : P.innerFace Q j k fs u z w)
    (ne : P.markB a ≠ P.markB u) : d ≠ w ∧ P.crossGap Q d w := by
  let η : Bits G v x l c' := fun _ => false
  have eq := run.opposite_readings wall surf one two ne η
  constructor
  · intro he
    rw [he] at eq
    exact iff_not_self eq
  intro U p
  have no (r : ∀ a, U a → (P.frame a).ad) (s : ∀ a, U a → (Q.frame a).bc) : False :=
    iff_not_self ((run.parity_walk η p r s).symm.trans eq)
  constructor
  · intro r
    apply byContradiction
    intro noQ
    exact no r (fun a h => byContradiction fun t => noQ ⟨a,h,(Q.frame_good a).mpr t⟩)
  intro s
  apply byContradiction
  intro noP
  exact no (fun a h => (P.frame_good a).mpr (fun z => noP ⟨a,h,z⟩)) s
end Xinghan.Joint
