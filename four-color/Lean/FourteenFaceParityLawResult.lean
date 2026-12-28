import FourteenFaceParityLawFace

/-! 同一张被选面表，三处彼此可分的那些面总是偶数张。因而负项里可删而不减重的选择数为奇数。 -/

namespace Xinghan.Joint.FaceParityLaw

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

open TriangleRatio (fixedEdge)


noncomputable def active (s : List V) (ts : List (Face V)) :=
  acc ts (fun f => mark (openFace s (ts.flatMap sides) f))

noncomputable def passive (s : List V) (ts : List (Face V)) :=
  acc ts (fun f => mark (¬ openFace s (ts.flatMap sides) f))

theorem length (xs : List X) (P : X → Prop) :
    acc xs (fun x => mark (P x)) + acc xs (fun x => mark (¬ P x)) = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [acc,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ] at ih ⊢
    have k : mark (P a) + mark (¬ P a) = 1 := by by_cases h : P a <;> simp [mark,h]
    omega

theorem law (w : Completion.scene G s v Y fs) (u : ts.Sublist fs) :
    active (s.erase v) ts % 2 = 0 ∧
    passive (s.erase v) ts % 2 = (ts.length : Int) % 2 := by
  have q : LayerBudget.real (s.erase v) ts :=
    fun i h => LayerBudget.scene w _ (u.subset h)
  have a := add (w.supp.1.erase _) (BoundaryParity.supports w u) q
  have b := projection w u
  have h : active (s.erase v) ts + passive (s.erase v) ts = ts.length :=
    length ts (openFace (s.erase v) (ts.flatMap sides))
  have r : passive (s.erase v) ts % 2 = (ts.length : Int) % 2 := a.symm.trans b
  exact ⟨by omega,r⟩

theorem actual (nd : s.Nodup) (a : inside s D) (b : inside s D') (t : flip D D' x y z)
    (i : x ∈ s) (j : y ∈ s) (l : z ∈ s) :
    size s D ≤ size s D' ↔ ¬ free s D x y z := by
  refine ⟨fun h k => ?_,TriangleRatio.dominate nd a b t i j l⟩
  have u := TriangleRatio.quarter nd a b t k
  have v := Alternating.exists_zero s D
  omega

end Xinghan.Joint.FaceParityLaw
