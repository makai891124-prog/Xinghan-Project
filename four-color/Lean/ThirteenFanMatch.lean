import ThirteenFanSkew

/-! 若两端都从公共 A 点开始排，同一格上的两个内部 A 点必须接到相反的根。 -/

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


def Panel.differentRoots (P : Panel G v x l f c) (σ τ : Bits G v x l c) (a b : V) :=
  (P.acWay σ (x p) a ∧ P.acWay τ (x s) b) ∨
  (P.acWay σ (x s) a ∧ P.acWay τ (x p) b)

theorem Panel.fan_match (P : Panel G v x l f c)
    (pair : P.onlyEdge σ τ u z) (hs : P.live σ) (ht : P.live τ)
    (uz : (cut G v).edge u z)
    (k : P.fixedSix u z y d a w b e) (other : P.fixedSix z u y i₁ i₂ i₃ i₄ e)
    (switch : P.rootSwitch σ τ u z y)
    (one : P.opposed σ a b) (two : P.opposed τ i₂ i₄) :
    P.differentRoots σ τ a i₂ ∧ P.differentRoots σ τ b i₄ := by
  have no {m n} (root : RootPair x m n) (l : P.acWay σ m a) (r : P.acWay σ n b)
      (l' : P.acWay τ m i₂) (r' : P.acWay τ n i₄) : False := by
    have fork : (P.acWay σ m y ∧ P.acWay τ n y) ∨ (P.acWay σ n y ∧ P.acWay τ m y) := by
      rcases root with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        rcases switch with ⟨p,q,_⟩|⟨p,q,_⟩ <;> first | exact .inl ⟨p.1,q.1⟩ | exact .inr ⟨p.1,q.1⟩
    rcases fork with ⟨x₁,x₂⟩|⟨x₁,x₂⟩
    · exact P.no_skew pair hs ht root k other x₁ x₂ l r uz l' r'
    exact P.no_skew (P.only_reverse pair) ht hs root other k x₂ x₁ l' r'
      ((cut G v).symm uz) l r
  rcases one with ⟨l,r⟩|⟨l,r⟩ <;> rcases two with ⟨s,t⟩|⟨s,t⟩
  · exact (no (.inl ⟨rfl,rfl⟩) l r s t).elim
  · exact ⟨.inl ⟨l,s⟩,.inr ⟨r,t⟩⟩
  · exact ⟨.inr ⟨l,s⟩,.inl ⟨r,t⟩⟩
  exact (no (.inr ⟨rfl,rfl⟩) l r s t).elim

theorem Panel.fan_roots (P : Panel G v x l f c) (all : P.allCross)
    (pair : P.onlyEdge σ τ u z) (hs : P.live σ) (ht : P.live τ)
    (uz : (cut G v).edge u z)
    (k : P.fixedSix u z y d a w b e) (other : P.fixedSix z u y i₁ i₂ i₃ i₄ e)
    (l : P.pivot σ u) (r : P.pivot τ z) :
    P.opposed σ a b ∧ P.opposed τ i₂ i₄ ∧ P.differentRoots σ τ y y ∧
      P.differentRoots σ τ a i₂ ∧ P.differentRoots σ τ b i₄ := by
  have one := P.other_two all hs ht pair k l
  have two := P.other_two all ht hs (P.only_reverse pair) other r
  have s := P.rootSwitch_rule pair hs ht l k.yA other.yA
  exact ⟨one,two,P.ac_swap_roots pair hs ht l k.yA other.yA,
    P.fan_match pair hs ht uz k other s one two⟩

end Xinghan.Joint
