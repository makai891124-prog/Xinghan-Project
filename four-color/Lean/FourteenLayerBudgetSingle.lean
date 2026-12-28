import FourteenTriangleRatioResult

/-! 一个面有三处不同，空项中的两点可以任意分开。单面项的权重总是空项的四分之一。 -/

namespace Xinghan.Joint.LayerBudget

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


def valid (s : List V) (f : Face V) :=
  f.1 ∈ s ∧ f.2.1 ∈ s ∧ f.2.2 ∈ s ∧ f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1

def real (s : List V) (fs : List (Face V)) := ∀ f ∈ fs, valid s f

theorem supported (h : valid s f₁) : inside s (sides f₁) := by
  have a := h.1
  have b := h.2.1
  have c := h.2.2.1
  simp [inside,sides,or_imp,forall_and,a,b,c]

theorem scene (w : Completion.scene G s v Y fs) : real (s.erase v) fs := by
  have a : Supports (cut G v) (s.erase v) := cut_support w.supp
  rintro ⟨x,y,z⟩ m
  obtain ⟨i,j,k⟩ := FiveProbes.triangle (x := x) (y := y) (z := z) w (.inl (.inl m))
  exact ⟨(a.2 _ _ i).1,(a.2 _ _ i).2,(a.2 _ _ j).2,
    fun (e : x = y) => (cut G v).irr y (e ▸ i),fun (e : y = z) => (cut G v).irr z (e ▸ j),
    fun (e : z = x) => (cut G v).irr x (e ▸ k)⟩

theorem empty (s : List V) (nd : s.Nodup) : weight s [] = 2 ^ s.length := by
  have h (p : V → Bool) : kernel [] p := fun _ => rfl
  have r : weight s [] = acc (switchCube s) (fun _ => 1) := by
    apply SignedSum.change
    intro p _
    simp [mark,h]
  rw [r,Alternating.constant s nd]

theorem separate (u : x ∈ s) (v : y ∈ s) (k : x ≠ y) :
    ¬ TriangleRatio.fixedEdge s [] x y := by
  intro h
  obtain ⟨p,m,r⟩ := cube_matches s (fun t => decide (x = t))
  have f := h p m (fun _ => rfl)
  simp [r x u,r y v,k] at f

theorem single (nd : s.Nodup) (h : valid s f₁) :
    4 * weight s [f₁] = weight s [] := by
  obtain ⟨x,y,z⟩ := f₁
  obtain ⟨i,j,k,a,b,c⟩ := h
  have q : inside s (sides (x,y,z)) := supported ⟨i,j,k,a,b,c⟩
  have r : flip [] (sides (x,y,z)) x y z := FacePair.flip.add [] x y z
  have u : free s [] x y z := ⟨separate i j a,separate j k b,separate k i c⟩
  simpa [weight] using (TriangleRatio.quarter nd (by simp [inside]) q r u).symm

end Xinghan.Joint.LayerBudget
