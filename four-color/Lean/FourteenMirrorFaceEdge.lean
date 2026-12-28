import FourteenSquareTurnResult

/-! 两份非全同报告在三角形上共用同号边，等价于二者逐点异或恒定。这个等价不需要给面的三条边编号。 -/

namespace Xinghan.Joint.MirrorFace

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

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum

open AdjacencySum (simple link)
variable {r : V → Bool} {f₀ g₀ : V → Int}

open IndependentFields (shift translate member)
open KernelThreads (tied)
open Probes (character)
open PairReading (read)
variable {t₀ : V → Bool} {χ : (V → Bool) → Int}

open Alternating (form realizes)
variable {f₁ : Face V} {D' : List (Edge V)}

open FacePair (flip)
open AdjacencySum (presents)
open TriangleMass (number)

open TriangleRatio (free)
open FaceExpansion (weight signed partition)
variable {f₂ : Face V}

open IndependentFields (completions)
open FiveMoment (level minority)
open FiveProbes (five)
open Xinghan.Shadow (next)
variable {F₁ : (V → Bool) → Int}

open Xinghan.Fixed (pos)
open Xinghan.Shadow (atSeat)
open TriangleRatio (fixedEdge)
open MarkedFaces (fixedPairs edgeSum)
variable {us vs : List (Face V)} {i₁ i₂ i₃ : Seat}


open DiskDual (diff)
open CornerSum (Weave along)
open KernelThreads (family weave fields corner pattern)
variable {I R : Type} {χ₁ : R → Int} {π : R → Bool}
  {φ : I → V → Bool} {ψ : I → V → V → Int}
  {C₀ : Weave R V fs D} {ρ τ : Seat → Bool}

open OuterKernel (trace)
variable {P₀ Q₀ : V → V → V → Prop}

open CornerPath (Slot joined value classes)
open CornerPath.Slot (first last)
variable {i₀ j₀ k₀ : Slot V} {A₀ B₀ : Slot V → Bool} {os : List (Slot V)}

variable {M N : Weave Bool V fs D} {V₀ : Type} {v₀ : V₀} {j₁ : Seat}

open AngleField (represents readAs sameOn)
open SingleSeat (plain constantWeight)
variable {Λ : Type} {K : List Λ} {a₁ b₁ : Λ} {κ μ : Λ → Bool} {δ : Bool}

open AngleCount (Tag labels coarser realizesAll totalClasses)
open CornerPath (surface)
variable {α β : Tag V}

open InnerCount (loops)
open MarkedFaces (localWeight mass block)
variable {ts₀ : List (Face V)}

open MixedFaces (mixed varies retained amount)
variable {C : Weave Λ V fs D}

open Xinghan.Fixed (Wheel Good)
open Chambers (tri)
variable {i₁' i₂' i₃' : Seat}
variable {P₁ : V → Prop} {ε : Bool} {α₁ β₁ : V → Color}

open AgreeSwitch (admissible part region flipAt)
variable {I₁ : Seat → V}

open WeakBoundary (pairAt)
open Xinghan.Fixed (cube_nodup)
variable {ω : (V → Bool) × (V → Bool)} {R₀ : V → Bool}
  {α₂ β₂ : Bool}

open TwinField (patch total bucket turn accepts)
variable {p₁ q₁ : Seat → Bool}

open TwinNumbers (beside beyond)
open StripFlow (sheet)
variable {φ₁ φ₂ : Seat → V → Bool}
  {b₁' b₂' b₃' b₄' b₅' : Bool}

open SquareTurn (clean compatible combine line readOne apart)
variable {F₂ : V → V → V → Int} {F₃ : V → V → V → Prop}

def equalOn (p q : V → Bool) (x y z : V) :=
  (p x ^^ q x) = (p y ^^ q y) ∧ (p y ^^ q y) = (p z ^^ q z)

def mixedAt (p : V → Bool) (x y z : V) := p x ≠ p y ∨ p y ≠ p z

theorem corner (h : mixedAt p x y z) (k : mixedAt q x y z) (a : p x = p y)
    (b : q x = q y) : equalOn p q x y z := by
  have u := SquareTurn.off (h.resolve_left (not_not.mpr a))
  have v' := SquareTurn.off (k.resolve_left (not_not.mpr b))
  simp [equalOn,a,b,u,v']

theorem spin (h : mixedAt p x y z) : mixedAt p y z x := by
  unfold mixedAt at *
  grind only

theorem back (h : equalOn p q y z x) : equalOn p q x y z :=
  ⟨(h.1.trans h.2).symm,h.1⟩

theorem sync (h : mixedAt p x y z) (k : mixedAt q x y z)
    (a : ¬clean p q x y z) : equalOn p q x y z := by
  have e : (p x = p y ∧ q x = q y) ∨ (p y = p z ∧ q y = q z) ∨ (p z = p x ∧ q z = q x) := by
    unfold clean SquareTurn.apart at a
    grind only
  rcases e with ⟨e,f⟩|⟨e,f⟩|⟨e,f⟩
  · exact corner h k e f
  · exact back (corner (spin h) (spin k) e f)
  exact back (back (corner (spin (spin h)) (spin (spin k)) e f))

theorem unpack (a : clean p q x y z) (h : equalOn p q x y z) : False := by
  have u (i j : V) (m : apart p q i j) (n : (p i ^^ q i) = (p j ^^ q j)) :
      p i ≠ p j := by
    intro k
    exact (m.resolve_left (not_not.mpr k)) ((AngleField.both n).mp k)
  have f := u _ _ a.1 h.1
  have g := u _ _ a.2.1 h.2
  exact u _ _ a.2.2 (h.1.trans h.2).symm (Gauge.bit_unique g (Ne.symm f))

theorem opposite (h : mixedAt p x y z) (k : mixedAt q x y z) :
    equalOn p q x y z ↔ ¬ clean p q x y z :=
  ⟨fun m e => unpack e m,sync h k⟩

end Xinghan.Joint.MirrorFace
