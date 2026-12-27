import ThirteenFanObstruction

/-! 每一端除去公共点后的两个 A 邻点必须分居两根。 -/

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


def Panel.opposed (P : Panel G v x l f c) (σ : Bits G v x l c) (a b : V) :=
  (P.acWay σ (x p) a ∧ P.acWay σ (x s) b) ∨
  (P.acWay σ (x s) a ∧ P.acWay σ (x p) b)

theorem Panel.root_not_all (P : Panel G v x l f c) (all : P.allCross)
    (ht : P.live τ) (pair : P.onlyEdge σ τ u z) (k : P.fixedSix u z y d a w b e)
    (o : P.constant_neighbor u n A) (not_here : ¬ P.acWay σ m n)
    (l₁ : P.acWay σ m a) (l₂ : P.acWay σ m b) : False := by
  have shared : P.acWay σ m y :=
    byContradiction fun no => P.no_double_root all ht pair k no l₁ l₂
  rcases k.where_a o with rfl|rfl|rfl
  · exact not_here shared
  · exact not_here l₁
  exact not_here l₂

theorem Panel.other_two (P : Panel G v x l f c) (all : P.allCross)
    (hs : P.live σ) (ht : P.live τ) (pair : P.onlyEdge σ τ u z)
    (k : P.fixedSix u z y d a w b e) (cut : P.pivot σ u) :
    P.opposed σ a b := by
  obtain ⟨⟨i,o,mi,mo,l,r⟩,_⟩ := cut
  have p₀ := P.root_not_all (m := x p) all ht pair k mo (fun h => P.roots_apart hs h r)
  have s₀ := P.root_not_all (m := x s) all ht pair k mi (P.roots_apart hs l)
  have r₁ := P.meets_s (σ := σ) all (P.finite.2 _ _ k.aA.1).1 (.inl (k.aA.2 _))
  have r₂ := P.meets_s (σ := σ) all (P.finite.2 _ _ k.bA.1).1 (.inl (k.bA.2 _))
  by_cases h : P.acWay σ (x p) a
  · exact .inl ⟨h,r₂ (p₀ h)⟩
  exact .inr ⟨r₁ h,byContradiction fun no => s₀ (r₁ h) (r₂ no)⟩

theorem Panel.opposed_read (P : Panel G v x l f c) (hs : P.live σ)
    (ca : P.constant_neighbor u a A) (cb : P.constant_neighbor u b A)
    (h : P.opposed σ a b) :
    (P.history σ a 1 = A ∧ P.history σ b 1 = D) ∨
    (P.history σ a 1 = D ∧ P.history σ b 1 = A) := by
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨(P.ac_one hs (ca.2 σ)).mp l,P.miss_one hs (cb.2 σ) r⟩
  exact .inr ⟨P.miss_one hs (ca.2 σ) l,(P.ac_one hs (cb.2 σ)).mp r⟩

end Xinghan.Joint
