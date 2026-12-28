import FourteenSeparatedFieldsAxes

/-! 两批互不接触的坐标，先证明任选一边单独换向不会改变其余任何坐标。 -/

namespace Xinghan.Joint.MixedAxes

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

open SeparatedFields (apart zone region family exchange covers_root)

theorem one (n : Supports G l) (a : fringe G Y Z) (j : cA ≠ β)
    (v : ∀ o, ¬port cA β o)
    (b : sample G l Y Z ρ i p q)
    (h : apart G (region G f cA β D) (region G f cA γ E))
    (d : independent G l (frame Y i) f cA β D)
    (e : independent G l (frame Y i) f cA γ E)
    (m : zone f (pair p q) (region G f cA β D) (region G f cA γ E) β γ)
    (u : x ∈ D) :
    ∃ r t, sample G l Y Z ρ i r t ∧
      zone f (pair r t) (region G f cA β D) (region G f cA γ E) β γ ∧
      (flag cA x r t ↔ ¬flag cA x p q) ∧
      ∀ y, y ∈ D ∨ y ∈ E → y ≠ x → (flag cA y r t ↔ flag cA y p q) := by
  have i' := SeparatedFields.separate h m d
  obtain ⟨k,y,z⟩ := i'.valid x u
  have r : ¬pinned G (frame Y i) (frame Z i) (pair p q) cA β x :=
    fun w => z (ColorPatch.avoid (TenSlices.fringeAt a i) b.2.2.1 j w v)
  obtain ⟨c,w⟩ := GateForest.change n k b y j r
  have g := SeparatedFields.invariant h m (covers_root d u)
  refine ⟨_,_,c,g,?_,?_⟩
  · change turn G (pair p q) cA β x x = cA ↔ pair p q x ≠ cA
    have q₀ := g.1 x (covers_root d u)
    unfold Two at q₀ y
    grind only
  intro o t s
  change turn G (pair p q) cA β x o = cA ↔ pair p q o = cA
  rcases t with t|t
  · rw [turn,paint_out (i'.apart x u o t s)]
  exact iff_of_eq (congrArg (fun z => z = cA)
    (SeparatedFields.still h m (covers_root d u) (fun l => h.disjoint _ l (covers_root e t))))

theorem changes (n : Supports G l) (a : fringe G Y Z)
    (h : apart G (region G f cA cC D) (region G f cA cD E))
    (d : independent G l (frame Y i) f cA cC D)
    (e : independent G l (frame Y i) f cA cD E) :
    BinaryWidth.changes G l Y Z ρ i (family f (region G f cA cC D) (region G f cA cD E))
      (flag cA) (D ++ E) := by
  intro p q b m x u
  rcases List.mem_append.mp u with j|j
  · obtain ⟨r,t,c,k,z,w⟩ := one n a (by decide) (fun o => (ColorPatch.ports o).1) b h d e m j
    exact ⟨r,t,c,k,z,fun y v => w y (List.mem_append.mp v)⟩
  obtain ⟨r,t,c,k,z,w⟩ := one n a (by decide) (fun o => (ColorPatch.ports o).2.1)
    b (exchange h) e d (SeparatedFields.reverse m) j
  exact ⟨r,t,c,SeparatedFields.reverse k,z,fun y v => w y (List.mem_append.mp v).symm⟩

end Xinghan.Joint.MixedAxes
