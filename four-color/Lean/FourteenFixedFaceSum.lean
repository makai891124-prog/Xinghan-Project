import FourteenFaceParityLawResult

/-! 固定一张真实三角面，在它的前面和后面分别任取子表，两行始终相差这同一张面。 -/

namespace Xinghan.Joint.FixedFace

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

open LayerBudget (valid real)
open FaceParityLaw (openFace)
variable {us vs : List (Face V)}


theorem inside_all (h : real s fs) : inside s (fs.flatMap sides) := by
  intro x y m
  obtain ⟨f,j,k⟩ := List.mem_flatMap.mp m
  exact LayerBudget.supported (h _ j) x y k

theorem step {F : List X → Int} (x : X) (l : List X) :
    acc (parts (x::l)) F = acc (parts l) (fun s => F s + F (x::s)) := by
  simp only [acc,parts,List.map_append,List.sum_append,List.map_map,Function.comp_def,sum_add]

theorem pair_sum {F : List X → Int} (x : X) (a b : List X) :
    acc (parts (a ++ x::b)) F =
      acc (parts a) (fun i => acc (parts b) (fun j => F (i++j) + F (i++x::j))) := by
  induction a generalizing F with
  | nil =>
    rw [List.nil_append,step,parts]
    simp [acc]
  | cons y a ih =>
    rw [List.cons_append,step,ih,step]
    apply SignedSum.change
    intro i _
    rw [acc,acc,acc,← sum_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    simp only [List.cons_append]
    omega

theorem local_real (h : real s (us ++ f₁::vs)) (i : fs.Sublist us) (j : ts.Sublist vs) :
    real s (fs ++ ts) ∧ real s (fs ++ f₁::ts) ∧ valid s f₁ := by
  have k : (fs ++ f₁::ts).Sublist (us ++ f₁::vs) := i.append (j.cons_cons _)
  have l : (fs ++ ts).Sublist (us ++ f₁::vs) := i.append (j.cons _)
  exact ⟨fun x m => h x (l.subset m),fun x m => h x (k.subset m),
    h _ (List.mem_append_right _ List.mem_cons_self)⟩

end Xinghan.Joint.FixedFace
