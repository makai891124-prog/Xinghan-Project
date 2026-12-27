import ThirteenCrossTie

/-! 四层各剩一个根时，每份实现至少需要 2n−4 条跨组边。在辅助图上仍无多余边。 -/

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
structure four_roots (G : Graph V) (s : List V) (Y : Seat → V) (f : Ink → Color)
    (d : V → Color) : Prop where
  origin : anchors G s Y f d
  joined : rooted G (Two d (f .A) (f .C)) s [Y p]

theorem four_lower (wheel : Wheel G v Y) (sup : Supports (cut G v) s)
    (hs : Supports H s) (ok : Boundary.Proper H.edge d₁)
    (ch : Chart (d₁ ∘ Y) p f) (pair : (f .B).1 = (f .C).1)
    (t : four_roots H s Y f d₁) : 4 * s.length ≤ mass H (mask d₁) s + 8 := by
  have k := has_palette ch pair
  have member (i : Seat) := (sup.2 _ _ (wheel.edge i)).1
  have p₀ : d₁ (Y p) = f .A := ch.read p
  have q₀ : d₁ (Y q) = f .B := ch.read q
  have s₀ : d₁ (Y .s) = f .C := ch.read .s
  have ab := rooted_lower hs t.origin.ab (by simp) (by simp [mem_piece,member,Two,q₀])
  have dc := rooted_lower hs t.origin.dc (by simp) (by simp [mem_piece,member,Two,s₀])
  have bd := rooted_lower hs t.origin.bd (by simp) (by simp [mem_piece,member,Two,q₀])
  have ac := rooted_lower hs t.joined (by simp) (by simp [mem_piece,member,Two,p₀])
  obtain ⟨m,n⟩ := k.double_count d₁ s
  rw [k.partition ok]
  simp only [layer,List.length_cons,List.length_nil] at *
  omega

theorem tie_roots (ch : Chart (d₁ ∘ Y) p f) (t : anchors G s Y f d₁) :
    four_roots (tie G (Y p) (Y .s)) s Y f d₁ := by
  have more (A : V → Prop) (l : List V) (h : rooted G A s l) :
      rooted (tie G (Y p) (Y .s)) A s l := by
    intro i mi ha
    obtain ⟨j,m,u⟩ := h i mi ha
    exact ⟨j,m,tie_walk _ _ u⟩
  refine ⟨⟨more _ _ t.ab,more _ _ t.dc,more _ _ t.ac,more _ _ t.bd⟩,?_⟩
  have p₀ : d₁ (Y p) = f .A := ch.read p
  have s₀ : d₁ (Y .s) = f .C := ch.read .s
  have ps : Y p ≠ Y .s := fun h => nomatch
    ch.separate (p₀.symm.trans ((congrArg d₁ h).trans s₀))
  intro i m c
  obtain ⟨j,u,h⟩ := t.ac i m c
  refine ⟨Y p,by simp,?_⟩
  simp at u
  rcases u with rfl|rfl
  · exact tie_walk _ _ h
  have v : (tie G (Y p) (Y .s)).edge (Y p) (Y .s) := .inr ⟨ps,.inl ⟨rfl,rfl⟩⟩
  refine Walk.append ?_ (tie_walk _ _ h)
  exact (Walk.start (.inl p₀)).step (.inl v) (.inr s₀)

theorem four_no_detour (wheel : Wheel G v Y) (sup : Supports (cut G v) s)
    (hs : Supports H s) (ok : Boundary.Proper H.edge d₁)
    (ch : Chart (d₁ ∘ Y) p f) (pair : (f .B).1 = (f .C).1)
    (t : four_roots H s Y f d₁) (e : mass H (mask d₁) s + 8 ≤ 4 * s.length) :
    noBypass H d₁ := by
  intro x y edge ne path
  have root : four_roots (skip H x y) s Y f d₁ := by
    refine ⟨t.origin.keep path,?_⟩
    intro i mi h
    obtain ⟨a,m,p⟩ := t.joined i mi h
    exact ⟨a,m,replace_edge path p⟩
  have sub : Supports (skip H x y) s := ⟨hs.1,fun _ _ t => hs.2 _ _ t.1⟩
  have z := four_lower wheel sup sub (fun i j a => ok i j a.1) ch pair root
  have q := mass_drop hs edge ne
  omega

end Xinghan.Joint.Crossing
