import ThirteenCrossLayers

/-! AB、DC、AC、BD 四层分别以一、一、二、一个点接根。五份根名额合并给出 2n−5 的下界。 -/

namespace Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

open Xinghan.Shadow (Seat Ink next raw Chart)
open Xinghan.Shadow.Seat
open Xinghan.Fixed (Wheel Good)
open Xinghan.Kempe (Color Link Two)
open Xinghan.BitFiber (mask)
variable {Y : Seat → V} {f : Ink → Color} {d₁ d₂ : V → Color}

open Xinghan.Shadow.Ink
variable {I J M N : Graph V} {b₀ c₀ : Color}
structure anchors (G : Graph V) (s : List V) (Y : Seat → V) (f : Ink → Color)
    (d : V → Color) : Prop where
  ab : rooted G (Two d (f .A) (f .B)) s [Y q]
  dc : rooted G (Two d (f .D) (f .C)) s [Y .s]
  ac : rooted G (Two d (f .A) (f .C)) s [Y p,Y .s]
  bd : rooted G (Two d (f .B) (f .D)) s [Y q]

theorem five_lower (wheel : Wheel G v Y) (sup : Supports (cut G v) s)
    (hs : Supports H s) (ok : Boundary.Proper H.edge d₁)
    (ch : Chart (d₁ ∘ Y) p f) (pair : (f .B).1 = (f .C).1)
    (a : anchors H s Y f d₁) : 4 * s.length ≤ mass H (mask d₁) s + 10 := by
  have k := has_palette ch pair
  have member (i : Seat) := (sup.2 _ _ (wheel.edge i)).1
  have p₀ : d₁ (Y p) = f .A := ch.read p
  have q₀ : d₁ (Y q) = f .B := ch.read q
  have s₀ : d₁ (Y .s) = f .C := ch.read .s
  have ps : Y p ≠ Y .s := fun h => k.ac (p₀.symm.trans ((congrArg d₁ h).trans s₀))
  have ab := rooted_lower hs a.ab (by simp) (by simp [mem_piece,member,Two,q₀])
  have dc := rooted_lower hs a.dc (by simp) (by simp [mem_piece,member,Two,s₀])
  have bd := rooted_lower hs a.bd (by simp) (by simp [mem_piece,member,Two,q₀])
  have ac := rooted_lower hs a.ac (by simp [ps]) (by simp [mem_piece,member,Two,p₀,s₀])
  obtain ⟨m,n⟩ := k.double_count d₁ s
  rw [k.partition ok]
  simp only [layer,List.length_cons,List.length_nil] at *
  omega

def boundaryLinks (G : Graph V) (s : List V) (Y : Seat → V) (d : V → Color) :=
  ∀ b c : Color, b.1 ≠ c.1 → ∀ i ∈ s, Two d b c i → ∃ k, Link G.edge d b c i (Y k)

theorem link_roots (wheel : Wheel G v Y) (ch : Chart (d₁ ∘ Y) p f)
    (pair : (f .B).1 = (f .C).1) (links : boundaryLinks (cut G v) s Y d₁)
    (path : Link (cut G v).edge d₁ (f .B) (f .D) (Y q) (Y .t)) :
    anchors (cut G v) s Y f d₁ := by
  have p₀ : d₁ (Y p) = f .A := ch.read p
  have q₀ : d₁ (Y q) = f .B := ch.read q
  have r₀ : d₁ (Y r) = f .A := ch.read r
  have s₀ : d₁ (Y .s) = f .C := ch.read .s
  have t₀ : d₁ (Y .t) = f .D := ch.read .t
  obtain ⟨ab,ac,ad,bc,bd,cd,g,k,z,_⟩ := has_palette ch pair
  have dc : (f .D).1 ≠ (f .C).1 := by grind only
  have at1 : (f .A).1 ≠ (f .C).1 := by grind only
  have at2 : (f .B).1 ≠ (f .D).1 := by grind only
  constructor
  · intro i m bi
    obtain ⟨j,pj⟩ := links _ _ z i m bi
    refine ⟨Y q,by simp,Walk.append ?_ (reverse_walk pj)⟩
    have t := pj.ends
    cases j
    · exact (Walk.start (.inr q₀)).step (.inr (wheel.edge p)) (.inl p₀)
    · exact .start (.inr q₀)
    · exact (Walk.start (.inr q₀)).step (.inl (wheel.edge q)) (.inl r₀)
    · unfold Two at t; grind only
    · unfold Two at t; grind only
  · intro i m bi
    obtain ⟨j,pj⟩ := links _ _ dc i m bi
    refine ⟨Y .s,by simp,Walk.append ?_ (reverse_walk pj)⟩
    have t := pj.ends
    cases j
    · unfold Two at t; grind only
    · unfold Two at t; grind only
    · unfold Two at t; grind only
    · exact .start (.inr s₀)
    exact (Walk.start (.inr s₀)).step (.inl (wheel.edge .s)) (.inl t₀)
  · intro i m bi
    obtain ⟨j,pj⟩ := links _ _ at1 i m bi
    have t := pj.ends
    cases j
    · exact ⟨Y p,by simp,reverse_walk pj⟩
    · unfold Two at t; grind only
    · refine ⟨Y .s,by simp,Walk.append ?_ (reverse_walk pj)⟩
      exact (Walk.start (.inr s₀)).step (.inr (wheel.edge r)) (.inl r₀)
    · exact ⟨Y .s,by simp,reverse_walk pj⟩
    unfold Two at t; grind only
  intro i m bi
  obtain ⟨j,pj⟩ := links _ _ at2 i m bi
  have t := pj.ends
  refine ⟨Y q,by simp,Walk.append ?_ (reverse_walk pj)⟩
  cases j
  · unfold Two at t; grind only
  · exact .start (.inl q₀)
  · unfold Two at t; grind only
  · unfold Two at t; grind only
  exact path

end Xinghan.Joint.Crossing
