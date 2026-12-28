import FourteenDiamondReadResult

/-! 在整张图的同一个双色分量上换色，再把结果读回有支撑的两份报告。 -/

namespace Xinghan.Joint.ColorPatch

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

def pinned (G : Graph V) (Y Z : Seat → V) (f : V → Color) (α β : Color) (x : V) :=
  ∃ j, Link G.edge f α β x (Y j) ∨ Link G.edge f α β x (Z j)

theorem convert (k : Kempe.Proper G.edge f) :
    SquareTurn.compatible G (fun x => (f x).1) (fun x => (f x).2) := by
  intro x y e
  unfold SquareTurn.apart
  exact Classical.or_iff_not_imp_left.mpr fun b d => k e (Prod.ext (Classical.byContradiction b) d)

theorem restore (b : sample G l Y Z ρ i p q) (k : Kempe.Proper G.edge f)
    (o : ∀ x, x ∉ l → f x = pair p q x)
    (d : ∀ j, f (frame Y i j) = pair p q (frame Y i j))
    (e : ∀ j, f (frame Z i j) = pair p q (frame Z i j)) :
    sample G l Y Z ρ i (fun x => (f x).1) (fun x => (f x).2) := by
  have h := b.2.2.1
  refine ⟨member.mpr ?_,member.mpr ?_,⟨?_,?_,convert k⟩,?_⟩
  · intro u t
    rw [o u t]
    exact member.mp b.1 u t
  · intro u t
    rw [o u t]
    exact member.mp b.2.1 u t
  · rw [← h.left]
    funext j
    simp [OuterKernel.trace,d,pair]
  · rw [← h.right]
    funext j
    simp [OuterKernel.trace,d,pair]
  rw [← b.2.2.2]
  funext j
  cases j <;> simp [phase,e,pair]

theorem support (n : Supports G l) (m : x ∈ l) (h : Link G.edge f α β x y) : y ∈ l := by
  cases h with
  | start => exact m
  | step _ e _ =>
    rcases e with e|e
    · exact (n.2 _ _ e).2
    exact (n.2 _ _ e).1

theorem alter (n : Supports G l) (m : x ∈ l) (b : sample G l Y Z ρ i p q)
    (a : Two (pair p q) α β x) (d : α ≠ β)
    (h : ¬pinned G (frame Y i) (frame Z i) (pair p q) α β x) :
    ∃ r t, sample G l Y Z ρ i r t ∧ restricted (pair p q) (pair r t) α β ∧
      pair p q x ≠ pair r t x ∧ pair r t x = Kempe.flip α β (pair p q x) := by
  let U := Link G.edge (pair p q) α β x
  let f := paint (pair p q) α β U
  have k : Kempe.Proper G.edge f :=
    swap_proper (DiamondRead.proper b.2.2.1.ok) (component_closed _ _ _ _ _)
  have d₁ (j) : ¬U (frame Y i j) := fun e => h ⟨j,.inl e⟩
  have d₂ (j) : ¬U (frame Z i j) := fun e => h ⟨j,.inr e⟩
  have u : U x := .start a
  have z : f x = Kempe.flip α β (pair p q x) := paint_in u
  refine ⟨_,_,restore b k (fun _ e => paint_out (fun g => e (support n m g)))
    (fun j => paint_out (d₁ j)) (fun j => paint_out (d₂ j)),?_,?_,z⟩
  · intro w c
    change pair p q w ≠ f w at c
    have r : U w := Classical.byContradiction fun v => c (paint_out v).symm
    exact r.ends
  change pair p q x ≠ f x
  rw [z]
  rcases a with t|t <;> simp [t,Kempe.flip,d,d.symm]

end Xinghan.Joint.ColorPatch
