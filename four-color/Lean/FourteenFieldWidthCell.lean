import FourteenFreeAxesRead

/-! 把抽象的独立二进制坐标做成同一张图上的双色换向。 -/

namespace Xinghan.Joint.FieldWidth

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

structure cell (G : Graph V) (B : (V → Bool) → (V → Bool) → Prop) (α β : Color) : Prop where
  different : α ≠ β
  outside : ∀ j, ¬port α β j
  same : ∀ p q r t, B p q → B r t → detail (pair p q) (pair r t) α β
  closed : ∀ p q, B p q → ∀ x,
    let g := turn G (pair p q) α β x
    B (fun y => (g y).1) (fun y => (g y).2)

theorem set (n : Supports G l) (a : fringe G Y Z) (e : cell G B α β)
    (b : sample G l Y Z ρ i p q) (u : B p q)
    (d : independent G l (frame Y i) (pair p q) α β W) (m : x ∈ W) :
    ∃ r t, sample G l Y Z ρ i r t ∧ B r t ∧ (flag α x r t ↔ ¬flag α x p q) ∧
      ∀ y ∈ W, y ≠ x → (flag α y r t ↔ flag α y p q) := by
  obtain ⟨k,j,z⟩ := d.valid x m
  have y : ¬pinned G (frame Y i) (frame Z i) (pair p q) α β x :=
    fun h => z (ColorPatch.avoid (TenSlices.fringeAt a i) b.2.2.1 e.different h e.outside)
  obtain ⟨c,h⟩ := GateForest.change n k b j e.different y
  refine ⟨_,_,c,e.closed _ _ u x,?_,?_⟩
  · change turn G (pair p q) α β x x = α ↔ pair p q x ≠ α
    have w := (e.same _ _ _ _ u (e.closed _ _ u x) x).1.mp j
    change turn G (pair p q) α β x x = α ∨ turn G (pair p q) α β x x = β at w
    unfold Two at j
    grind only
  intro y a k
  change turn G (pair p q) α β x y = α ↔ pair p q y = α
  rw [turn,paint_out (d.apart x m y a k)]

theorem axes (n : Supports G l) (a : fringe G Y Z) (e : cell G B α β)
    (u : B p q) (d : independent G l (frame Y i) (pair p q) α β W) :
    BinaryWidth.changes G l Y Z ρ i B (flag α) W :=
  fun _ _ b v _ m => set n a e b v (FreeAxes.distinct d (e.same _ _ _ _ u v)) m

theorem read (e : cell G B α β)
    (u : B p q) (d : covers G l (frame Y i) (pair p q) α β W) :
    BinaryWidth.faithful G l Y Z ρ i B (flag α) W := by
  intro r t p₁ q₁ b c j k
  have y := FreeAxes.transfer d (e.same _ _ _ _ u j)
  unfold covers at y
  apply FreeAxes.coordinates (e.same _ _ _ _ j k) _ b c
  intro x z
  apply y x
  refine ⟨z.1,z.2.1,?_⟩
  rintro ⟨j₀,h⟩
  exact z.2.2 ⟨Shadow.atSeat (TenSlices.index i) j₀,h⟩

theorem count_cell (n : Supports G l) (a : fringe G Y Z) (e : cell G B α β)
    (b : sample G l Y Z ρ i p q) (u : B p q)
    (d : basis G l (frame Y i) (pair p q) α β W) :
    tally G l Y Z ρ i B = (2:Int)^W.length :=
  BinaryWidth.exact_width n.1 d.indep.nodup (axes n a e u d.indep) (read e u d.span) b u

end Xinghan.Joint.FieldWidth
