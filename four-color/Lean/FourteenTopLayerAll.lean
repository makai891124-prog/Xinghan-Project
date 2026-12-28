import FourteenTopLayerLost

/-! 若十对边界读数全被固定，整个核在五环上取常值。少了一对则修正因子严格小于十二。 -/

namespace Xinghan.Joint.TopLayer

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


theorem all_ten (w : Completion.scene G s v Y fs) :
    fixedPairs (s.erase v) fs Y = 10 := by
  have h (a b : Seat) : edgeSum (s.erase v) fs (Y a) (Y b) = 1 := by
    have j : fixedEdge (s.erase v) (fs.flatMap sides) (Y a) (Y b) := by
      intro p _ k
      have e := (constant w p).mp k
      exact (e a).trans (e b).symm
    simp [edgeSum,mark,j]
  simp only [fixedPairs,five,h]
  rfl

theorem bounds (l : List V) (ts : List (Face V)) (x y : V) :
    edgeSum l ts x y ≤ 1 := by unfold edgeSum mark; split <;> omega

theorem upper (l : List V) (ts : List (Face V)) (Y : Seat → V) : fixedPairs l ts Y ≤ 10 := by
  have f (F : Seat → V) : five (fun i => edgeSum l ts (Y i) (F i)) ≤ 5 := by
    have e (i) := bounds l ts (Y i) (F i)
    have := e .p
    have := e .q
    have := e .r
    have := e .s
    have := e .t
    simp only [five]
    omega
  exact Int.add_le_add (f (fun i => Y (next i))) (f (fun i => Y (next (next i))))

theorem all_edges (h : fixedPairs l ts Y = 10) (i : Seat) :
    fixedEdge l (ts.flatMap sides) (Y i) (Y (next i)) := by
  have e (j) := bounds l ts (Y j) (Y (next j))
  have d (j) := bounds l ts (Y j) (Y (next (next j)))
  have := e .p
  have := e .q
  have := e .r
  have := e .s
  have := e .t
  have := d .p
  have := d .q
  have := d .r
  have := d .s
  have := d .t
  simp only [fixedPairs,five] at h
  have k : edgeSum l ts (Y i) (Y (next i)) = 1 := by cases i <;> omega
  unfold edgeSum mark at k
  split at k
  · assumption
  · omega

theorem contained (w : Completion.scene G s v Y fs) (h : fixedPairs (s.erase v) ts Y = 10)
    (m : p ∈ switchCube (s.erase v)) (k : kernel (ts.flatMap sides) p) :
    kernel (fs.flatMap sides) p := by
  apply (constant w p).mpr
  intro i
  have u (j) := all_edges h j p m k
  have a := u .p
  have b := u .q
  have c := u .r
  have d := u .s
  simp only [next] at a b c d
  cases i <;> grind only

theorem strict_loss (h : loss l D E) (u : ∀ p ∈ switchCube l, kernel E p → kernel D p) :
    size l E < size l D := by
  let f := fun p => mark (kernel D p) - mark (kernel E p)
  have k (p) (m : p ∈ switchCube l) : 0 ≤ f p := by
    by_cases r : kernel E p
    · simp [f,mark,r,u p m r]
    simp only [f,show mark (kernel E p) = 0 by simp [mark,r],Int.sub_zero]
    exact marked _
  obtain ⟨_,p,m,a,b⟩ := h
  have j := (SignedSum.positive k).mpr ⟨p,m,by simp [f,mark,a,b]⟩
  have e : acc (switchCube l) (fun p => f p + mark (kernel E p)) = size l D := by
    simp [f,size]
  rw [acc,sum_add] at e
  change acc _ _ + size l E = size l D at e
  omega

end Xinghan.Joint.TopLayer
