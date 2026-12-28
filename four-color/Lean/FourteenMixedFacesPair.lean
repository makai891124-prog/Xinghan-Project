import FourteenPurePathsResult

/-! 若一份报告把指定面读成全同，切换这一面后同一份报告原样保留，符号恰好相反。 -/

namespace Xinghan.Joint.MixedFaces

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

def varies (p : V → Bool) (f : Face V) :=
  p f.1 ≠ p f.2.1 ∨ p f.2.1 ≠ p f.2.2

def mixed (fs : List (Face V)) (p : V → Bool) := ∀ f ∈ fs, varies p f

noncomputable def piece (p : V → Bool) (ts : List (Face V)) :=
  (-1 : Int) ^ ts.length * mark (kernel (ts.flatMap sides) p)

theorem membership (nd : s.Nodup) (a : inside s ((us++f₁::vs).flatMap sides))
    (t : ¬ varies p f₁) :
    kernel ((us++f₁::vs).flatMap sides) p ↔ kernel ((us++vs).flatMap sides) p := by
  obtain ⟨x,y,z⟩ := f₁
  have k : (us++vs).Sublist (us++(x,y,z)::vs) :=
    (List.Sublist.refl us).append ((List.Sublist.refl vs).cons _)
  have r : inside s ((us++vs).flatMap sides) :=
    fun i j m => a i j ((BoundaryParity.side_sub k).subset m)
  have h : p x = p y ∧ p y = p z := by simpa [varies] using t
  exact FacePair.stable a r nd (BoundaryParity.remove us vs x y z) h.1 (h.1.trans h.2)

theorem cancel (nd : s.Nodup) (a : inside s (fs.flatMap sides))
    (e : fs = us ++ f₁ :: vs) (k : ¬ varies p f₁)
    (i : ts.Sublist us) (j : ts₀.Sublist vs) :
    piece p (ts++ts₀) + piece p (ts++f₁::ts₀) = 0 := by
  subst fs
  have b := i.append (j.cons_cons f₁)
  have d : inside s ((ts++f₁::ts₀).flatMap sides) :=
    fun x y h => a _ _ ((BoundaryParity.side_sub b).subset h)
  rw [piece,piece,membership nd d k,List.length_append,List.length_append,
    List.length_cons,← Nat.add_assoc,Int.pow_succ]
  grind only

end Xinghan.Joint.MixedFaces
