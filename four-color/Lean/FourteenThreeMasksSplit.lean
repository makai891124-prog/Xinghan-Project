import FourteenThreeMasksCost

/-! 固定第一位，异位边的两侧第三点是否异色也已固定。总数扣去本投影的标记数，任何补全读数都一样。 -/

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
open Xinghan.Joint.Eliminate (validFaces)
open Xinghan.Joint.StripFlow (sheet)
open Xinghan.Joint.OddFlow (insideList)
open Xinghan.Joint.BinaryRows (row row_at)
open Xinghan.Joint.Relative (one)
open Xinghan.Joint.Repaint (first second)
open Xinghan.Joint.OneSeat (single)
variable {g : V → Color} {μ h : V → Bool} {p : V → Int}
  {α β γ δ : Int} {i₁ i₂ : Seat}
open Xinghan.Joint.SquareStep (small double narrow feeds)
variable {A B : V → V → Prop} {F : (V → V → Prop) → Prop}
  {b₁ b₂ : (V → V → Prop) → Int}
open Xinghan.Joint.UnitCuts
variable {Q : Face V → Int} {f : Face V} {P : V → V → Int}
open Xinghan.Joint.FaceCuts
open Xinghan.Joint.PortField (inlet admissible)
variable {i₃ i₄ o : Seat}
open Xinghan.Joint.PortPairs
open Xinghan.Joint.SquareStep (label centered)
open Xinghan.Joint.Completion (tones)
open Xinghan.Joint.Directed (path)
open Xinghan.Joint.CommonEdge (compatible cutSide)
open Xinghan.Joint.FaceSwitch (inner off fee over possible change)
open Xinghan.Joint.RouteCost (accepts trip atLeast)
variable {p₁ : V → Int}
open Xinghan.Joint.FaceSwitch (avoids)
open Xinghan.Joint.GrowRegion (bypass)
open Xinghan.Joint.FaceSwitch (adjust)
variable {P₁ : V → V → Int}
open Xinghan.Joint.BinaryRows (works)
variable {L : (V → V → Int) → Int} {T : V → V → Int}
open Xinghan.Joint.Forms (probe vanishes constantOn dot)
open Xinghan.Joint.FaceParity (countAt thin mixed)
open Xinghan.Joint.ChangeField (routes)
open Xinghan.Joint.OddFlow (payment)
open Xinghan.Joint.ParityMarks (reads)
variable {ν : V → Bool}
open Xinghan.Joint.Prescribe (fits realized)
open Xinghan.Joint.FaceParity (diff)
open Xinghan.Joint.SquareStep (pairOnly)
open Xinghan.Joint.Slots (choice includes completion lone compatibleWith)
variable {R : V → V → Int} {θ : Int}
open Xinghan.Joint.TopCut (front checks saturates paid)
open Xinghan.Joint.Prescribe (polarity)
open Xinghan.Joint.Gap (charge balanced)
open Xinghan.Joint.Feasibility (anchor passes)
variable {M N : V → V → Int}
open Xinghan.Joint.Detach (unbroken contained size)
variable {P₂ : V → V → Int}
open Xinghan.Joint.SignCount (exterior)
open Xinghan.Joint.Enlarge (marks dominates)
variable {g₁ g₂ : V → Color} {r : Color → Color}
open Xinghan.Joint.Orbit (records)

theorem determined (m : sheet G v Y fs) (a : Proper (cut G v).edge g)
    (n : CyclicFace fs x y z) (f : CyclicFace fs y x w) (k : first g x ≠ first g y) :
    g z = g w ↔ first g z = first g w := by
  obtain ⟨_,i,j⟩ := tri_edges m.shortest.1.1 n
  obtain ⟨_,p,q⟩ := tri_edges m.shortest.1.1 f
  refine ⟨fun h => congrArg Prod.fst h,fun h => Prod.ext h ?_⟩
  change second g z = second g w
  by_cases e : first g x = first g z
  · rw [Repaint.steady a ((cut G v).symm j) e,Repaint.steady a p (e.trans h)]
  have l := bit_unique k e
  rw [Repaint.steady a i l,Repaint.steady a ((cut G v).symm q) (l.trans h)]

noncomputable def fixedCost (fs : List (Face V)) (μ : V → Bool) (x y : V) : Int :=
  if μ x = μ y then 0 else unitOf (∃ z w,
    CyclicFace fs x y z ∧ CyclicFace fs y x w ∧ μ z ≠ μ w)

theorem fixed_at (m : sheet G v Y fs) (n : CyclicFace fs x y z) (f : CyclicFace fs y x w)
    (k : μ x ≠ μ y) : fixedCost fs μ x y = unitOf (μ z ≠ μ w) := by
  rw [fixedCost,ite_eq_right k]
  apply congrArg unitOf
  apply propext
  constructor
  · rintro ⟨a,b,i,j,r⟩
    have h := Core.one_third m.wheel m.shortest (rotate (rotate n)) (rotate (rotate i))
    have t := Core.one_third m.wheel m.shortest (rotate (rotate f)) (rotate (rotate j))
    rwa [h,t]
  exact fun t => ⟨z,w,n,f,t⟩

theorem local_eq (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : Proper (cut G v).edge g) (t : records fs D T g) (i : (x,y) ∈ D) :
    live fs g x y = T x y % 2 + fixedCost fs (first g) x y := by
  obtain ⟨⟨z,n⟩,⟨w,f⟩⟩ := OddFlow.sidesOf d i
  have j := t x y i
  rw [OddFlow.live m a n f] at j
  rw [actual m n f]
  by_cases h : first g x = first g y
  · rw [fixedCost,ite_eq_left h,Int.add_zero,unitOf]
    split <;> grind only
  rw [fixed_at m n f h,ne_eq,determined m a n f h]
  have k : T x y % 2 ≠ 1 := fun e => h (j.mpr e).1
  have b : T x y % 2 = 0 := by omega
  rw [b,Int.zero_add]

theorem split (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : Proper (cut G v).edge g) (t : records fs D T g) :
    cost fs D g = size D T + total D (fixedCost fs (first g)) := by
  rw [cost,size,← total_add]
  exact total_on (fun _ _ i => local_eq m d a t i)

end Xinghan.Joint.ThreeMasks
