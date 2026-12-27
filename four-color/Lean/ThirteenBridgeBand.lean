import ThirteenBridgeNoTwo

/-! 每条双色边恰有一个 BC 端，按它是否在控制分量来标记边。 -/

namespace Xinghan.Joint.Bridge

open Xinghan.Joint.Stream Pulse Shore Surgery Core
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

open Xinghan.Kempe (Color Link Two)
variable {d₁ : V → Color} {b₀ c₀ : Color}

def half (G : Graph V) (R J : V → Prop) (d₁ : V → Color) (b₀ c₀ : Color) (z : V) :=
  (d₁ z = b₀ ∧ J z) ∨
  (d₁ z = c₀ ∧ ∃ i, R i ∧ d₁ i = b₀ ∧ J i ∧ G.edge z i)

def band (R : V → Prop) (d₁ : V → Color) (b₀ c₀ : Color) (z : V) :=
  R z ∧ Two d₁ b₀ c₀ z

def meeting (G : Graph V) (R J : V → Prop) (d₁ : V → Color) (b₀ c₀ : Color) (z : V) :=
  R z ∧ d₁ z = c₀ ∧
    (∃ i, R i ∧ d₁ i = b₀ ∧ J i ∧ G.edge z i) ∧
    (∃ i, R i ∧ d₁ i = b₀ ∧ ¬J i ∧ G.edge z i)

theorem pair_mark (e : G.edge x y) (r : A y) (h : d₁ x = c₀) (g : d₁ y = b₀) (J : V → Prop) :
    (half G A J d₁ b₀ c₀ x ∧ half G A J d₁ b₀ c₀ y) ∨
    (half G A (fun i => ¬J i) d₁ b₀ c₀ x ∧ half G A (fun i => ¬J i) d₁ b₀ c₀ y) := by
  by_cases k : J y
  · exact .inl ⟨.inr ⟨h,y,r,g,k,e⟩,.inl ⟨g,k⟩⟩
  exact .inr ⟨.inr ⟨h,y,r,g,k,e⟩,.inl ⟨g,k⟩⟩

theorem band.covered (ok : Boundary.Proper G.edge d₁) (A J : V → Prop) (b₀ c₀ : Color) :
    cover G (band A d₁ b₀ c₀) (half G A J d₁ b₀ c₀) (half G A (fun i => ¬J i) d₁ b₀ c₀) := by
  rintro x y e ⟨u,g|g⟩ ⟨v,h|h⟩
  · exact (ok _ _ e (g.trans h.symm)).elim
  · exact (pair_mark (G.symm e) u h g J).imp And.symm And.symm
  · exact pair_mark e v g h J
  exact (ok _ _ e (g.trans h.symm)).elim

theorem half.both (k : b₀ ≠ c₀) (p : band A d₁ b₀ c₀ z)
    (h : half G A J d₁ b₀ c₀ z) (m : half G A (fun i => ¬J i) d₁ b₀ c₀ z) :
    meeting G A J d₁ b₀ c₀ z := by
  rcases h with t|t <;> rcases m with g|g
  · exact (g.2 t.2).elim
  · exact (k (t.1.symm.trans g.1)).elim
  · exact (k (g.1.symm.trans t.1)).elim
  exact ⟨p.1,t.1,t.2,g.2⟩
end Xinghan.Joint.Bridge
