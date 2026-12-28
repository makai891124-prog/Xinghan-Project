import FourteenSixRootsDirect

/-! 相邻两个时间缺口的交接。把上一层和下一层各增加一列，比较没有丢失的报告。 -/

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

structure window (G : Graph V) (l : List V) (Y Z : Seat → V) (ρ : Seat → Bool)
    (N : Int) (x y z : V) (i : Time) : Prop where
  face : tri G x y z
  alt : alternating (grid G l Y Z ρ) N x
  left : ab (grid G l Y Z ρ) N y i
  right : ab (grid G l Y Z ρ) N z (i+1+1)
  mid : frame3 (grid G l Y Z ρ) N x y z (i+1)

theorem build (a : table G Y N (grid G l Y Z ρ))
    (f : alternating (grid G l Y Z ρ) N x) (e : tri G x y z)
    (b : NearSplit.regular (grid G l Y Z ρ) N y) (c : NearSplit.regular (grid G l Y Z ρ) N z)
    (h : hole (grid G l Y Z ρ) N x y i) (k : hole (grid G l Y Z ρ) N x z (i+2)) :
    window G l Y Z ρ N x y z i :=
  ⟨e,f,JointSlots.center a f h b,by rw [Ten.two_ticks]; exact JointSlots.center a f k c,
    JointSlots.times a f h k b c⟩

theorem motion (G : Graph V) (Y : Seat → V) (p q : V → Bool) (m : x ∈ l) :
    move G l Y q p x = p x ↔ patch G q false x (Y .r) := by
  rw [PhaseMass.value G Y p q m]
  by_cases t : patch G q false (Y .r) x
  · simp [AgreeSwitch.flipAt,t,show patch G q false x (Y .r) from reverse_walk t]
  have u : ¬patch G q false x (Y .r) := fun b => t (reverse_walk b)
  simp [AgreeSwitch.flipAt,t,u]

theorem first_link (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (b : sample (cut G v) l Y Z ρ (i+1) p q)
    (h : window (cut G v) l Y Z ρ N x y z i) (c : pair p q y = cA) :
    patch (cut G v) q false y (frame Y (i+1) .r) := by
  have t := FourBeat.same h.left (SharedTruth.step n w d a b).1
  have j := (n.2 _ _ h.face.1).2
  apply (motion (cut G v) (frame Y (i+1)) p q j).mp
  have f : p y = q y := (congrArg Prod.fst c).trans (congrArg Prod.snd c).symm
  exact (f.trans t).symm

theorem second_link (n : Supports (cut G v) l) (w : Wheel G v Y) (d : ¬DoubleUse G v)
    (a : fringe (cut G v) Y Z) (b : sample (cut G v) l Y Z ρ (i+1) p q)
    (h : window (cut G v) l Y Z ρ N x y z i) (c : pair p q z = cA) :
    patch (cut G v) p false z (frame Y (i+1) .p) := by
  obtain ⟨r,k⟩ := FourBeat.before n w d a b
  have g := (SharedTruth.step n w d a k).1
  have u := (DiamondRead.from_one (DiamondRead.together h.face b h.mid)
    (DiamondRead.together h.face g h.mid) (.inl (Prod.ext rfl ((FourBeat.locked h.alt b g).mp rfl)))).2.2
  have t := FourBeat.same h.right k
  have j := (n.2 _ _ h.face.2.1).2
  rw [← TenSlices.step Y (i+1)]
  change patch (cut G v) p false z (frame Y (i+1+1) .r)
  apply (motion (cut G v) (frame Y (i+1+1)) r p j).mp
  have f : q z = p z := (congrArg Prod.snd c).trans (congrArg Prod.fst c).symm
  exact (congrArg Prod.snd u).symm.trans (f.trans t.symm)

end Xinghan.Joint.TwinAnchor
