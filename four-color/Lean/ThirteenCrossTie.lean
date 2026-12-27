import ThirteenCrossPairs

/-! 把两根临时接合，仅在辅助图上多一条边。原图可由删边恢复。 -/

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
def tie (G : Graph V) (x y : V) : Graph V where
  edge a b := G.edge a b ∨ a ≠ b ∧ ((a = x ∧ b = y) ∨ (a = y ∧ b = x))
  symm e := e.imp G.symm (fun t => ⟨t.1.symm,t.2.elim (fun w => .inr w.symm) (fun w => .inl w.symm)⟩)
  irr i e := e.elim (G.irr i) (fun t => t.1 rfl)

theorem tie_support (sup : Supports G s) (mx : x ∈ s) (my : y ∈ s) :
    Supports (tie G x y) s := by
  refine ⟨sup.1,?_⟩
  rintro i j (t|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩)
  · exact sup.2 _ _ t
  · exact ⟨mx,my⟩
  exact ⟨my,mx⟩

theorem tie_proper (ok : Boundary.Proper G.edge d₁) (e : d₁ x ≠ d₁ y) :
    Boundary.Proper (tie G x y).edge d₁ := by
  rintro i j (t|⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩)
  · exact ok _ _ t
  · exact e
  exact e.symm

theorem tie_upper (sup : Supports G s) (mx : x ∈ s) (my : y ∈ s) (d : h x ≠ h y) :
    mass (tie G x y) h s ≤ mass G h s + 2 := by
  by_cases e : G.edge x y
  · have eq : mass (tie G x y) h s = mass G h s := by
      apply degreeSum_congr (G := band (tie G x y) h) (H := band G h)
      intro i j _ _
      have t := G.symm e
      simp only [tie,band]
      grind only
    omega
  have xy : x ≠ y := fun t => d (congrArg h t)
  have add : (tie G x y).edge x y := .inr ⟨xy,.inl ⟨rfl,rfl⟩⟩
  have more := mass_drop (tie_support sup mx my) add d
  have eq : mass (skip (tie G x y) x y) h s = mass G h s := by
    apply degreeSum_congr (G := band (skip (tie G x y) x y) h) (H := band G h)
    intro i j _ _
    have t : ¬G.edge y x := fun a => e (G.symm a)
    simp only [tie,skip,band]
    grind only
  omega

theorem tie_walk (x y : V) (p : Walk G.edge A a b) :
    Walk (tie G x y).edge A a b := by
  induction p with
  | start h => exact .start h
  | step w e h ih => exact ih.step (.inl (.inl (undirect e))) h

theorem tie_back (p : Walk (tie G x y).edge A a b) (avoid : ¬A x ∨ ¬A y) :
    Walk G.edge A a b := by
  induction p with
  | start h => exact .start h
  | @step i j w e h ih =>
    have q := undirect (G := tie G x y) e
    have t := w.ends
    apply ih.step _ h
    apply Or.inl
    change G.edge i j ∨ _ at q
    rcases q with u | ⟨_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact u
    · exact (avoid.elim (· t) (· h)).elim
    exact (avoid.elim (· h) (· t)).elim

end Xinghan.Joint.Crossing
