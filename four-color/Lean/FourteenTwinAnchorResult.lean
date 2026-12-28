import FourteenTwinAnchorJoin

/-! 同一个 A 根由另一个 A 根的不可达性识别。两份分组的根选择严格相反。 -/

namespace Xinghan.Joint.TwinAnchor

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

open TwinField (patch)
open PhaseMass (move)
open HalfWindow (hole)

theorem unique (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (b : sample (cut G v) l Y Z ρ (i+1) p q)
    (h : window (cut G v) l Y Z ρ N x y z i) :
    (meeting (cut G v) p q y z (frame Y (i+1) .r) ↔ pair p q x = cC) ∧
    (meeting (cut G v) p q y z (frame Y (i+1) .p) ↔ pair p q x = cD) := by
  have j := (n.2 _ _ h.face.1).1
  have f := joined n w d a b h
  have u : pair p q x = cD → ¬meeting (cut G v) p q y z (frame Y (i+1) .r) :=
    fun g t => FourBeat.misses n w d a b j h.alt (one_more t.2 h.face.2.2 (congrArg Prod.snd g))
  have m : pair p q x = cC → ¬meeting (cut G v) p q y z (frame Y (i+1) .p) :=
    fun g t => FourBeat.other n w d a b j h.alt
      (one_more t.1 ((cut G v).symm h.face.1) (congrArg Prod.fst g))
  have z := DiamondRead.bounds.2.2
  grind only

theorem both (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (m : 0 < N)
    (h : window (cut G v) l Y Z ρ N x y z i) :
    ∃ p q r t, sample (cut G v) l Y Z ρ (i+1) p q ∧ sample (cut G v) l Y Z ρ (i+1) r t ∧
      meeting (cut G v) p q y z (frame Y (i+1) .r) ∧
      meeting (cut G v) r t y z (frame Y (i+1) .p) ∧
      ¬DiamondRead.joined (cut G v) l Y Z ρ (i+1) p q r t := by
  obtain ⟨⟨p,q,b,f⟩,⟨r,t,c,g⟩⟩ := DiamondRead.both m h.mid
  refine ⟨p,q,r,t,b,c,(unique n w d a b h).1.mpr f,(unique n w d a c h).2.mpr g,?_⟩
  intro e
  exact DiamondRead.bounds.2.2 (f.symm.trans ((DiamondRead.locked h.face h.mid e).1.trans g))

end Xinghan.Joint.TwinAnchor
