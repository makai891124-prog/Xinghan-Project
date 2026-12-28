import FourteenTinyFiberResult

/-! 从两份真实着色导出有向关系。若 u 采用第二份读数，哪些邻点不能继续沿用第一份。 -/

namespace Xinghan.Joint.ForcedChange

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

open ColorPatch (port pinned anchored rim)

open PulseMass (live count)
open SignedSum (mark acc)
variable {B C : (V → Bool) → (V → Bool) → Prop}

variable {P : V → Prop}

def arrow (G : Graph V) (f g : V → Color) (u w : V) :=
  G.edge u w ∧ g u = f w

def closed (G : Graph V) (f g : V → Color) (P : V → Prop) :=
  ∀ u w, P u → arrow G f g u w → P w

noncomputable def blend (P : V → Prop) (f g : V → Color) (u : V) :=
  if P u then g u else f u

theorem exact (b : Kempe.Proper G.edge f) (c : Kempe.Proper G.edge g) :
    Kempe.Proper G.edge (blend P f g) ↔ closed G f g P := by
  constructor
  · intro k u w t e
    by_cases a : P w
    · exact a
    have q := k e.1
    rw [blend,blend,ite_eq_left t,ite_eq_right a] at q
    exact False.elim (q e.2)
  intro k u w e d
  by_cases a : P u <;> by_cases h : P w <;> simp [blend,a,h] at d
  · exact c e d
  · exact h (k u w a ⟨e,d⟩)
  · exact a (k w u h ⟨G.symm e,d.symm⟩)
  exact b e d

theorem agree (m : f x = g x) (P : V → Prop) : blend P f g x = f x := by
  simp [blend,m]

theorem rim_same (b : sample G l Y Z ρ i p q) (c : sample G l Y Z ρ i r t)
    (j : Seat) : pair p q (frame Y i j) = pair r t (frame Y i j) :=
  Prod.ext (congrFun (b.2.2.1.left.trans c.2.2.1.left.symm) j)
    (congrFun (b.2.2.1.right.trans c.2.2.1.right.symm) j)

theorem pins (a : fringe G Y Z) (b : sample G l Y Z ρ i p q) (c : sample G l Y Z ρ i r t)
    (j : Seat) : pair p q (frame Z i j) = pair r t (frame Z i j) := by
  have g := PhaseSteps.read (TenSlices.fringeAt a i) b.2.2.1 j
  have u := PhaseSteps.read (TenSlices.fringeAt a i) c.2.2.1 j
  rw [b.2.2.2] at g
  rw [c.2.2.2] at u
  exact g.trans u.symm

theorem splice (a : fringe G Y Z) (b : sample G l Y Z ρ i p q) (c : sample G l Y Z ρ i r t)
    (h : closed G (pair p q) (pair r t) P) :
    ∃ p' q', sample G l Y Z ρ i p' q' ∧ pair p' q' = blend P (pair p q) (pair r t) := by
  have k := (exact (DiamondRead.proper b.2.2.1.ok) (DiamondRead.proper c.2.2.1.ok)).mpr h
  have z (u) (m : u ∉ l) : pair p q u = pair r t u :=
    Prod.ext ((member.mp b.1 _ m).trans (member.mp c.1 _ m).symm)
      ((member.mp b.2.1 _ m).trans (member.mp c.2.1 _ m).symm)
  exact ⟨_,_,ColorPatch.restore b k (fun _ m => agree (z _ m) P)
    (fun j => agree (rim_same b c j) P) (fun j => agree (pins a b c j) P),rfl⟩

end Xinghan.Joint.ForcedChange
