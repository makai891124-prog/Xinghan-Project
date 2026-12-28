import FourteenMarkedFacesResult

/-! 五个根位各自都有一份实现。故外圈没有弦，任何实面都至少含有一个非外圈点。 -/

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


def exterior (Y : Seat → V) (x : V) := ∃ i, x = Y i

theorem no_chord (w : Completion.scene G s v Y fs) (i : Seat) :
    ¬ (cut G v).edge (Y i) (Y (next (next i))) := by
  obtain ⟨g,k⟩ := (w.views i).first
  have e (o : Seat) : g (pos Y i o) = Completion.tones (Shadow.raw o) := by
    simpa only [Function.comp_apply,Shadow.at_p] using k.chart.read o
  intro m
  exact k.proper _ _ m ((e .p).trans (e .r).symm)

theorem near (w : Completion.scene G s v Y fs) (e : (cut G v).edge (Y i₁) (Y i₂)) :
    i₂ = next i₁ ∨ i₁ = next i₂ := by
  have a : i₁ ≠ i₂ := by rintro rfl; exact (cut G v).irr _ e
  have u : i₂ ≠ next (next i₁) := fun k => no_chord w i₁ (k ▸ e)
  have r : i₁ ≠ next (next i₂) := fun k => no_chord w i₂ (k ▸ (cut G v).symm e)
  have f : ∀ i j : Seat, j = i ∨ j = next i ∨ j = next (next i) ∨
      i = next (next j) ∨ i = next j := by
    intro i j
    have h := Shadow.redo i j
    generalize Shadow.atSeat (Shadow.back i) j = k at h
    subst j
    cases k
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl (Shadow.cycle i).symm)))
    · exact .inr (.inr (.inr (.inr (Shadow.cycle i).symm)))
  have := f i₁ i₂
  grind only

theorem no_three (w : Completion.scene G s v Y fs) (e : Chambers.tri (cut G v) x y z) :
    ¬(exterior Y x ∧ exterior Y y ∧ exterior Y z) := by
  rintro ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩
  have ring (a b c : Seat) (h : b = next a ∨ a = next b)
      (r : c = next b ∨ b = next c) (t : a = next c ∨ c = next a) : False := by
    have d (i : Seat) : i ≠ next i := by cases i <;> intro m <;> contradiction
    have f (i : Seat) : i ≠ next (next (next i)) := by cases i <;> intro m <;> contradiction
    grind only
  exact ring i j k (near w e.1) (near w e.2.1) (near w e.2.2)

end Xinghan.Joint.TopLayer
