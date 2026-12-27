import ThirteenCrossAmount

/-! 同一分组中的两份实现相减。一个分量两侧对同一种外色的边数差，等于两侧点数差。 -/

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
variable {D₀ : V → Prop} {a₀ : Color} {n : Nat}

def balance (G : Graph V) (s : List V) (A B K : V → Prop) :=
  edges G s s A K + ones s B = edges G s s B K + ones s A

theorem balance_of_difference
    (h₁ : edges G s s A K + n = ones s A + ones s K)
    (h₂ : edges G s s B K + n = ones s B + ones s K) :
    balance G s (fun i => A i ∧ ¬B i) (fun i => B i ∧ ¬A i) K := by
  have p (L R : V → Prop) :
      edges G s s L K = edges G s s (fun i => L i ∧ ¬R i) K +
        edges G s s (fun i => L i ∧ R i) K ∧
      ones s L = ones s (fun i => L i ∧ ¬R i) + ones s (fun i => L i ∧ R i) :=
    ⟨edges_add _ _ _ _ (by intro; grind only) (by intro; grind only),
      ones_add _ (by intro; grind only) (by intro; grind only)⟩
  obtain ⟨a,b⟩ := p A B
  obtain ⟨c,d⟩ := p B A
  rw [show (fun i => B i ∧ A i) = (fun i => A i ∧ B i) from
    funext fun _ => propext and_comm] at c d
  unfold balance
  omega

theorem balance_of_rows (first : fits G s d₁ b₀ a₀ n) (last : fits G s d₂ b₀ a₀ n)
    (u : Boundary.Proper G.edge d₁) (v : Boundary.Proper G.edge d₂)
    (ba : b₀ ≠ a₀)
    (only : ∀ i, d₁ i ≠ d₂ i ↔ D₀ i)
    (group : ∀ i, D₀ i → d₁ i = b₀ ∨ d₁ i = c₀)
    (flip : ∀ i, D₀ i → d₂ i = b₀ ∨ d₂ i = c₀)
    (ca : c₀ ≠ a₀) :
    balance G s (fun i => D₀ i ∧ d₁ i = b₀) (fun i => D₀ i ∧ d₁ i = c₀) (shade d₁ a₀) := by
  have no (i : V) := only i
  have f (i : V) := group i
  have g (i : V) := flip i
  have keep : shade d₂ a₀ = shade d₁ a₀ := by
    funext i
    have := no i
    have r := f i
    have t := g i
    unfold shade
    exact propext (by grind only)
  have p : (fun i => shade d₁ b₀ i ∧ ¬shade d₂ b₀ i) = (fun i => D₀ i ∧ d₁ i = b₀) := by
    funext i
    have := no i
    unfold shade
    exact propext (by grind only)
  have q : (fun i => shade d₂ b₀ i ∧ ¬shade d₁ b₀ i) = (fun i => D₀ i ∧ d₁ i = c₀) := by
    funext i
    have := no i
    have r := f i
    have t := g i
    unfold shade
    exact propext (by grind only)
  have next := last.amount v ba
  rw [keep] at next
  have w := balance_of_difference (first.amount u ba) next
  rwa [p,q] at w

theorem edges_right (G : Graph V) (s : List V) (A : V → Prop)
    {D : V → Prop} (d : ∀ i, K i → ¬D i) (q : ∀ i, B i ↔ K i ∨ D i) :
    edges G s s A B = edges G s s A K + edges G s s A D := by
  rw [edges_symm G s s A B,edges_add _ _ _ _ d q,edges_symm G s s K A,edges_symm G s s D A]

theorem balance.mixed {C : V → Prop}
    (p : balance G s A B K) (q : balance G s A B C) :
    edges G s s A (fun i => K i ∧ ¬C i) + edges G s s B (fun i => C i ∧ ¬K i) =
    edges G s s B (fun i => K i ∧ ¬C i) + edges G s s A (fun i => C i ∧ ¬K i) := by
  have f (X L R : V → Prop) :
      edges G s s X L = edges G s s X (fun i => L i ∧ ¬R i) +
        edges G s s X (fun i => L i ∧ R i) :=
    edges_right _ _ _ (by intro; grind only) (by intro; grind only)
  have x := f A K C
  have y := f B K C
  have z := f A C K
  have w := f B C K
  rw [show (fun i => C i ∧ K i) = (fun i => K i ∧ C i) from
    funext fun _ => propext and_comm] at z w
  unfold balance at *
  omega

end Xinghan.Joint.Crossing
