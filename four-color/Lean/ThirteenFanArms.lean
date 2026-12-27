import ThirteenFanMirror

/-! 两个公共第三点之间的相对次序。用两个位置作根，允许对换。 -/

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

variable {i₁ i₂ i₃ i₄ i₅ i₆ : V} {k₁ k₂ k₃ k₄ k₅ k₆ : V}
variable {y m n : V} {δ : Bits G v x l c}


def RootPair (x : Seat → V) (m n : V) :=
  (m = x p ∧ n = x s) ∨ (m = x s ∧ n = x p)

theorem RootPair.rev (k : RootPair x m n) : RootPair x n m :=
  k.elim (fun h => .inr ⟨h.2,h.1⟩) (fun h => .inl ⟨h.2,h.1⟩)

theorem Panel.apart_at (P : Panel G v x l f c)
    (hs : P.live σ) (root : RootPair x m n) (one : P.acWay σ m a) (two : P.acWay σ n a) :
    False := by
  rcases root with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact P.roots_apart hs one two
  exact P.roots_apart hs two one

def Panel.crossArm (P : Panel G v x l f c) (σ τ : Bits G v x l c) (m n z o : V) :=
  o = v ∨ o = z ∨ P.acWay σ n o ∨ P.acWay τ m o

def Panel.elseArm (P : Panel G v x l f c) (σ τ : Bits G v x l c) (m n u z o : V) :=
  ¬ P.crossArm σ τ m n z o ∧ o ≠ u

theorem Panel.cross_support (P : Panel G v x l f c) (ht : P.live τ)
    (root : RootPair x m n) (pair : P.onlyEdge σ τ u z)
    (e : P.constant_neighbor u y A) (right : P.acWay τ n y) :
    ∀ o, P.crossArm σ τ m n z o → o ≠ u := by
  have uv : u ≠ v := e.1.2.2
  have uz : u ≠ z := fun eq => P.ac_bd_disjoint
    (σ := σ) (a := u) (.inr (eq.symm ▸ pair.2.1)) (.inl pair.1)
  rintro _ (rfl|rfl|l|r) h
  · exact uv h.symm
  · exact uz h.symm
  · subst_vars
    exact P.ac_bd_disjoint (Walk.ends l) (.inl pair.1)
  subst_vars
  exact P.apart_at ht root (Walk.step r (.inr e.1) (.inl (e.2 τ))) right

theorem Panel.else_ac (P : Panel G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (root : RootPair x m n) (pair : P.onlyEdge σ τ u z) (av : a ≠ v)
    (l : P.acWay σ m a) (r : P.acWay τ n a) : P.elseArm σ τ m n u z a := by
  refine ⟨?_,?_⟩
  · rintro (off|rfl|h|h)
    · exact av off
    · exact P.ac_bd_disjoint (Walk.ends r) (.inl pair.2.2.2.1)
    · exact P.apart_at hs root l h
    exact P.apart_at ht root h r
  rintro rfl
  exact P.ac_bd_disjoint (Walk.ends l) (.inl pair.1)

theorem Panel.else_d (P : Panel G v x l f c) (pair : P.onlyEdge σ τ u z)
    (h : P.constant_neighbor u d D) : P.elseArm σ τ m n u z d := by
  refine ⟨?_,fun eq => G.irr _ (eq ▸ h.1.1)⟩
  rintro (off|rfl|l|r)
  · exact h.1.2.1 off
  · exact nomatch P.chart.separate (pair.2.1.symm.trans (h.2 σ))
  · exact P.ac_bd_disjoint (Walk.ends l) (.inr (h.2 σ))
  exact P.ac_bd_disjoint (Walk.ends r) (.inr (h.2 τ))

end Xinghan.Joint
