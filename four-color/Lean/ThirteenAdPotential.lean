import ThirteenAdRead

/-! 以自由分量为单位计入出。每个三角形至少有一条边保留同一分组。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)

variable {θ : Bool}


open Xinghan.Flux (Integrates)
variable {φ₀ : V → Int} {k : K G v x l c}

noncomputable def Panel.transfer (P : Panel G v x l f c) (j k : K G v x l c)
    (a b : V) : Int :=
  unitOf (P.onBit j a ∧ P.onBit k b) - unitOf (P.onBit j b ∧ P.onBit k a)

theorem Panel.reverse_transfer (P : Panel G v x l f c) (j k : K G v x l c) (a b : V) :
    P.transfer j k a b = -P.transfer j k b a := by
  unfold transfer
  omega

theorem Panel.base_zero (P : Panel G v x l f c) (j k : K G v x l c)
    (ab : (cut G v).edge a b) (r : mask c a = mask c b) (d : V) :
    P.transfer j k a b + P.transfer j k b d + P.transfer j k d a = 0 := by
  have e : Reach (cut G v).edge c a b := (here _ _ _).step (.inl ⟨ab,r⟩) trivial
  have eq (g : K G v x l c) : P.onBit g a ↔ P.onBit g b := by
    unfold onBit
    rw [tag_eq (lanePin x l) e]
  simp only [transfer,eq]
  omega

theorem Panel.exact_transfer (P : Panel G v x l f c) (j k : K G v x l c)
    (fill : TriangleSpan (cut G v).edge) : Integrates (cut G v).edge (P.transfer j k) := by
  refine TriangleSpan.exact (H := cut G v) fill (P.reverse_transfer j k) ?_
  intro a b d ab bd da
  by_cases r : mask c a = mask c b
  · exact P.base_zero j k ab r d
  by_cases t : mask c b = mask c d
  · have := P.base_zero j k bd t a
    omega
  have l : mask c d = mask c a := by
    cases i : mask c a <;> cases h : mask c b <;> cases l : mask c d <;> grind only
  have := P.base_zero j k da l b
  omega

def Panel.potential (P : Panel G v x l f c) (j k : K G v x l c) (φ₀ : V → Int) :=
  ∀ a b, (cut G v).edge a b → P.transfer j k a b = φ₀ b - φ₀ a

theorem Panel.same_level (P : Panel G v x l f c) (pot : P.potential j k φ₀)
    (r : Reach (cut G v).edge c a b) : φ₀ a = φ₀ b := by
  induction r with
  | start => rfl
  | @step i z m e _ ih =>
    have r := Reduction.undirect (G := cut G v) (e.imp And.left And.left)
    have eq := tag_eq (lanePin x l) ((here _ _ _).step e trivial)
    have f := pot i z r
    simp only [transfer,onBit,eq] at f
    omega

theorem Panel.no_level_change (P : Panel G v x l f c) (pot : P.potential j k φ₀)
    (e : (cut G v).edge a b) (h : (¬P.onBit j a ∧ ¬P.onBit j b) ∨
      (¬P.onBit k a ∧ ¬P.onBit k b)) : φ₀ a = φ₀ b := by
  have l := pot a b e
  rcases h with t|t <;> simp [transfer,t.1,t.2] at l <;> omega

theorem Panel.level_step (P : Panel G v x l f c) (pot : P.potential j k φ₀)
    (ne : j ≠ k) (e : (cut G v).edge a b) (l : P.onBit j a) (r : P.onBit k b) :
    φ₀ b = φ₀ a + 1 := by
  have no : ¬P.onBit j b := by
    intro m
    exact ne (Option.some.inj (m.symm.trans r))
  have s := pot a b e
  simp [transfer,l,r,no,unitOf] at s
  omega

end Xinghan.Joint
