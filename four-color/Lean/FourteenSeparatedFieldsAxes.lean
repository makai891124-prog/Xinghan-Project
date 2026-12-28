import FourteenSeparatedFieldsBlend

/-! 区域外的顶点不变，区域内的每个轴仍只能改变自身。 -/

namespace Xinghan.Joint.SeparatedFields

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

open CrossGate (left right star)

open GateExact (detail)
open GateForest (turn)
open LastPort (loose)
variable {D E W : List V} {φ : V → (V → Bool) → (V → Bool) → Prop}

open FreeAxes (independent covers basis flag)
open FieldWidth (left_exact right_exact left_min right_min)
variable {m j₁ k₁ : Nat}

open Xinghan.Kempe (Adj)
variable {P Q : V → Prop} {f₀ f₁ f₂ : V → Color}

theorem still (h : apart G (region G f cA β D) Q)
    (m : zone f g (region G f cA β D) Q β γ)
    (k : region G f cA β D x)
    (z : ¬region G f cA β D y) : turn G g cA β x y = g y := by
  apply paint_out
  intro a
  obtain ⟨u,j,t⟩ := k
  exact z ⟨u,j,CycleForest.join t (inside h m ⟨u,j,t⟩ a)⟩

theorem invariant (h : apart G (region G f cA β D) Q)
    (m : zone f g (region G f cA β D) Q β γ)
    (k : region G f cA β D x) :
    zone f (turn G g cA β x) (region G f cA β D) Q β γ := by
  refine ⟨?_,?_,?_⟩
  · intro y u
    have t := m.1 y u
    by_cases w : Link G.edge g cA β x y
    · unfold Two turn
      rw [paint_in w]
      rcases t with j|j <;> simp [j,Kempe.flip]
    unfold turn Two
    rw [paint_out w]
    exact t
  · intro y u
    unfold Two
    rw [still h m k (fun e => h.disjoint y e u)]
    exact m.2.1 _ u
  exact fun y u v => (still h m k u).trans (m.2.2 y u v)

theorem separate (h : apart G (region G f cA β D) Q)
    (m : zone f g (region G f cA β D) Q β γ)
    (d : independent G l Y f cA β D) :
    independent G l Y g cA β D := by
  refine ⟨d.nodup,?_,?_⟩
  · intro x e
    have y := covers_root d e
    refine ⟨(d.valid _ e).1,m.1 _ y,?_⟩
    rintro ⟨o,t⟩
    exact (d.valid x e).2.2 ⟨o,inside h m y t⟩
  exact fun x j y k t v => d.apart x j y k t (inside h m (covers_root d j) v)

theorem nodup (h : apart G (region G f cA β D) (region G f cA γ E))
    (d : independent G l Y f cA β D) (e : independent G l Y f cA γ E) :
    (D ++ E).Nodup := by
  apply List.nodup_append.mpr
  exact ⟨d.nodup,e.nodup,fun _ a _ b z => h.disjoint _ (covers_root d a) (covers_root e (z.symm ▸ b))⟩

end Xinghan.Joint.SeparatedFields
