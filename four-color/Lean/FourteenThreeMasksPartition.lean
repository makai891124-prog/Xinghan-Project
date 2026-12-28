import FourteenThreeMasksOptimal
import ThirteenRelayStep

/-! 两位有三个非零读数。一条异色对边的标记恰归其中之一。 -/

namespace Xinghan.Joint.ThreeMasks

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Xinghan.Joint.Gauge
open Xinghan.Joint.StripFlow (sheet)
open Xinghan.Joint.OddFlow (insideList current)
open Xinghan.Joint.Repaint (first second)
open Xinghan.Joint.Detach (unbroken size)
open Xinghan.Joint.ChangeField (routes)
open Xinghan.Joint.Prescribe (realized fits)
open Xinghan.Joint.Orbit (records)
variable {g g₁ g₂ : V → Color} {r : Color → Color}
  {μ ν : V → Bool} {T M N : V → V → Int} {A : V → V → Prop}

theorem interchange : Function.Injective (Prod.swap : Color → Color) :=
  fun _ _ h => congrArg Prod.swap h

theorem equal_bits {a b : Color} :
    (Relay.retag a).1 = (Relay.retag b).1 ↔ (a.1 = b.1 ↔ a.2 = b.2) := by
  change (xor a.1 a.2 = xor b.1 b.2) ↔ _
  have h (x y : Bool) : xor x y = true ↔ x ≠ y := by
    cases x <;> cases y <;> simp
  rw [Bool.eq_iff_iff,h,h]
  rw [ne_eq,ne_eq,Bool.eq_iff_iff (a:=a.1) (b:=a.2),Bool.eq_iff_iff (a:=b.1) (b:=b.2),
    Bool.eq_iff_iff (a:=a.1) (b:=b.1), Bool.eq_iff_iff (a:=a.2) (b:=b.2)]
  grind only

theorem bit (m : sheet G v Y fs) (d : insideList Y fs D) (i : (x,y) ∈ D)
    (a : Proper (cut G v).edge g) (n : CyclicFace fs x y z) (f : CyclicFace fs y x w)
    (h : Function.Injective r) :
    current fs (r ∘ g) x y % 2 = 1 ↔
      (r (g x)).1 = (r (g y)).1 ∧ g z ≠ g w := by
  rw [Prescribe.live_mod m d i,OddFlow.live m (g:=r ∘ g) (fun _ _ e k => a _ _ e (h k)) n f]
  simp only [first,Function.comp_apply,ne_eq,h.eq_iff]

theorem partition (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : Proper (cut G v).edge g) (i : (x,y) ∈ D) :
    live fs g x y = current fs g x y % 2 + current fs (Prod.swap ∘ g) x y % 2 +
      current fs (Relay.retag ∘ g) x y % 2 := by
  obtain ⟨⟨z,n⟩,⟨w,f⟩⟩ := OddFlow.sidesOf d i
  have h : current fs g x y % 2 = 1 ↔ (g x).1 = (g y).1 ∧ g z ≠ g w :=
    bit m d i a n f (show Function.Injective (@id Color) from fun _ _ e => e)
  have t : current fs (Prod.swap ∘ g) x y % 2 = 1 ↔ (g x).2 = (g y).2 ∧ g z ≠ g w :=
    bit m d i a n f interchange
  have u := bit m d i a n f Relay.retag_inj
  rw [equal_bits] at u
  have j : ¬((g x).1 = (g y).1 ∧ (g x).2 = (g y).2) :=
    fun b => a _ _ (OddFlow.edgeOf m d i) (Prod.ext b.1 b.2)
  rw [actual m n f,unitOf]
  split <;> grind only

theorem count (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : Proper (cut G v).edge g) :
    cost fs D g = size D (current fs g) + size D (current fs (Prod.swap ∘ g)) +
      size D (current fs (Relay.retag ∘ g)) := by
  unfold cost size
  rw [← total_add,← total_add]
  exact total_on (fun _ _ i => partition m d a i)

end Xinghan.Joint.ThreeMasks
