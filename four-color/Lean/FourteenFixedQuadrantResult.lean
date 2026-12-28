import FourteenFixedQuadrantShared

/-! 可以任取端点标架时，一对区域能否共享一架坐标只需一个方向上的分离和另一个方向上的同向界限。 -/

namespace Xinghan.Joint.FixedQuadrant

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open DoubleControl (permit recover kept observe)
variable {X F I R : Type} {A B : X → Prop} {S : V → X → Prop}
  {p q : X} {f : V → Color} {H : F → X → R × R} {t₀ : R}

variable [LE R]

def bothways (t₀ : R) (H : F → X → R × R) (S : V → X → Prop)
    (G : Graph V) :=
  ∀ x y, G.edge x y → grant t₀ H (S x) (S y) (true,true) (false,true)

def two (G : Graph V) :=
  ∃ h : V → Bool, ∀ x y, G.edge x y → h x ≠ h y

theorem enough (b : bothways t₀ H S G) (k : two G) : ∃ f, split t₀ H S G f := by
  obtain ⟨h,e⟩ := k
  refine ⟨fun x => (h x,true),?_⟩
  intro x y a
  refine ⟨fun j => e _ _ a (congrArg Prod.fst j),?_⟩
  dsimp only
  have u := e x y a
  cases v : h x <;> cases w : h y
  · exact False.elim (u (v.trans w.symm))
  · obtain ⟨i,j,k⟩ := b y x (G.symm a)
    exact ⟨i,k,j⟩
  · exact b x y a
  exact False.elim (u (v.trans w.symm))

theorem exact_two (anti : ∀ a b : R, a ≤ b → b ≤ a → a = b)
    (e : faithful H) (m : adjacent S G) (b : bothways t₀ H S G) :
    (∃ f, split t₀ H S G f) ↔ two G := by
  refine ⟨?_,enough b⟩
  rintro ⟨f,k⟩
  exact ⟨_,binary anti e m k⟩

def sight (t₀ : R) (H : F → X → R × R) (S : V → X → Prop)
    (f : V → Color) (visits : I → V → Prop) (φ : I → F) :=
  ∀ i x, visits i x → permit (contains t₀ H (f x)) (S x) (φ i)

theorem time (h : Xinghan.Boundary.Proper G.edge f) (visits : I → V → Prop)
    (u : ∀ x y, G.edge x y → ∃ i, visits i x ∧ visits i y) {φ : I → F}
    (k : sight t₀ H S f visits φ) : split t₀ H S G f := by
  intro x y a
  obtain ⟨i,r,t⟩ := u _ _ a
  exact ⟨h x y a,φ i,k _ _ r,k _ _ t⟩

theorem time_triangle (anti : ∀ a b : R, a ≤ b → b ≤ a → a = b)
    (e : faithful H) (m : adjacent S G)
    (a : G.edge x y) (b : G.edge y z) (c : G.edge z x)
    (visits : I → V → Prop) (u : ∀ x y, G.edge x y → ∃ i, visits i x ∧ visits i y)
    (φ : I → F) (k : sight t₀ H S f visits φ) : ¬Xinghan.Boundary.Proper G.edge f :=
  fun t => triangle (t₀ := t₀) anti e m a b c ⟨_,time t visits u k⟩

end Xinghan.Joint.FixedQuadrant
