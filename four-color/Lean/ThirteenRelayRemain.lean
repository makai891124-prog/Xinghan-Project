import ThirteenRelayOnly

/-! 两份单例占去两个小块。三块情形的大块只剩两个位置，每个位置都已确定。 -/

namespace Xinghan.Joint.Relay

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Completion (tones separate scene)
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.Shadow (Ink Seat Chart)
open Xinghan.Fixed (pos lanePin Good Wheel)
open Xinghan.BitFiber
open Xinghan.Flux (Surface)
variable {Y Z : Seat → V} {α β γ δ η θ ι : V → Color} {ts : List (Face V)} {o : Seat}

variable {p : Panel G v Y l tones α} {q : Panel G v Y l tones β}
variable {r₀ : Panel G v Y l tones γ} {D₀ : List (V → Color)}

structure singles (p : Panel G v Y l tones α) (θ ι : V → Color) : Prop where
  ok : p.legal θ
  fine : p.legal ι
  diff : θ ≠ ι
  only : unique_row p θ
  alone : unique_row p ι

theorem singles.masks (h : singles p θ ι) : mask θ ≠ mask ι :=
  fun e => h.diff (h.alone _ h.ok e)

theorem double_at.occupied (d : double_at p δ η) (h : Trio p q r₀)
    (t : singles p θ ι) :
    (mask θ = mask β ∧ mask ι = mask γ) ∨ (mask θ = mask γ ∧ mask ι = mask β) := by
  have a := d.small h t.ok t.only
  have b := d.small h t.fine t.alone
  have n := t.masks
  grind only

def remaining (p : Panel G v Y l tones α) (δ η : V → Color) :=
  ∀ θ ι, singles p θ ι → ∀ ξ, p.legal ξ → ξ ≠ θ → ξ ≠ ι → ξ = δ ∨ ξ = η

theorem double_at.exact (d : double_at p δ η) (h : Trio p q r₀)
    (k : p.space.length = 2 * q.space.length) : remaining p δ η := by
  intro θ ι t ξ x y z
  have a := d.occupied h t
  have count : q.space.length = 1 :=
    a.elim (fun a => singleton_size p q h.ab t.only a.1)
      (fun b => singleton_size p q h.ab t.alone b.2)
  have i : mask ξ ≠ mask θ := fun e => y (t.only _ x e)
  have j : mask ξ ≠ mask ι := fun e => z (t.alone _ x e)
  have m := h.covers _ x
  have g : mask ξ = mask α := by grind only
  exact two_only (by omega : p.space.length ≤ 2) d.left d.right d.diff
    (p.space_spec.mpr ⟨x,g⟩)

end Xinghan.Joint.Relay
