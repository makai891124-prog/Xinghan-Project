import FourteenCrossGateSwap

/-! 若任意出发和到达读数都能在交界处用合法实现拼接，两批读数的总重就不超过全组。 -/

namespace Xinghan.Joint.CrossGate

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

open Xinghan.Shadow (Ink)
open Xinghan.Ten (outer integer_lift)
open Xinghan.Flux (Surface)
open EqualEvents (decode)
open PhaseMass (mass move)
open RimPhase (track)
open SharedTruth (date)
variable {F H : Time → V → Color}

open ReturnGate (atLayer)
open Xinghan.Fixed (cube_nodup)
variable {k : Nat}

open ReturnMass (tally go tone)
open ReturnGate (first second)
variable {T : ReturnGate.Film V}

def joinable (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (i : Time) (B C : (V → Bool) → (V → Bool) → Prop) :=
  ∀ p q r t, sample G l Y Z ρ i p q → sample G l Y Z ρ i r t → B p q → C r t →
    ∃ e h, sample G l Y Z ρ i e h ∧ second (pair e h) (pair p q) ∧ first (pair e h) (pair r t)

theorem capacity (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (h : joinable (cut G v) l Y Z ρ i B C) :
    tally (cut G v) l Y Z ρ i B + tally (cut G v) l Y Z ρ i C ≤ mass (cut G v) l Y Z ρ := by
  have u : tally (cut G v) l Y Z ρ i B ≤
      tally (cut G v) l Y Z ρ (atLayer i 10) (fun p q => ¬C p q) := by
    apply ReturnMass.many n w d a
    intro p q b k _ g
    have c := ReturnMass.valid n w d a b 10
    rw [ReturnGate.ten] at c
    obtain ⟨e,f,o,r,t⟩ := h _ _ _ _ b c k g
    exact sep n w d a s o b r t
  rw [ReturnGate.ten] at u
  have e : tally (cut G v) l Y Z ρ i C + tally (cut G v) l Y Z ρ i (fun p q => ¬C p q) =
      mass (cut G v) l Y Z ρ :=
    (PulseMass.diff _ _ _ _ _ C).trans (TenSlices.uniform n w d a ρ i)
  omega

theorem complete (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (s : Surface (cut G v).edge Y fs)
    (h : joinable (cut G v) l Y Z ρ i B B) :
    2 * tally (cut G v) l Y Z ρ i B ≤ mass (cut G v) l Y Z ρ := by
  have k := capacity n w d a s h
  omega

def left (f : V → Color) (p q : V → Bool) := first f (pair p q)
def right (f : V → Color) (p q : V → Bool) := second f (pair p q)
def star (f : V → Color) (p q : V → Bool) := left f p q ∨ right f p q

theorem reflL (f : V → Color) : first f f := fun _ => ⟨Iff.rfl,Iff.rfl⟩

theorem reflR (f : V → Color) : second f f := fun _ => ⟨Iff.rfl,Iff.rfl⟩

theorem sameL (e : first f (pair p q)) (h : first f (pair r t)) :
    first (pair p q) (pair r t) :=
  fun x => ⟨(e x).1.symm.trans (h x).1,(e x).2.symm.trans (h x).2⟩

theorem sameR (e : second f (pair p q)) (h : second f (pair r t)) :
    second (pair p q) (pair r t) :=
  fun x => ⟨(e x).1.symm.trans (h x).1,(e x).2.symm.trans (h x).2⟩

theorem into (b : sample G l Y Z ρ i p q) :
    joinable G l Y Z ρ i (star (pair p q)) (left (pair p q)) := by
  intro e f r t o _ g u
  rcases g with j|j
  · exact ⟨e,f,o,reflR _,sameL j u⟩
  exact ⟨p,q,b,j,u⟩

theorem out (b : sample G l Y Z ρ i p q) :
    joinable G l Y Z ρ i (right (pair p q)) (star (pair p q)) := by
  intro e f r t _ c g u
  rcases u with j|j
  · exact ⟨p,q,b,g,j⟩
  exact ⟨r,t,c,sameR j g,reflL _⟩

end Xinghan.Joint.CrossGate
