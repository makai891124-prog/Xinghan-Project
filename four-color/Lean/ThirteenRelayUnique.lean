import ThirteenRelayLegal

/-! 若分组的每个连通分量都碰到边界，那么同一边界、同一分组只能有一份实现。 -/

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

def unique_row (p : Panel G v Y l tones α) (β : V → Color) :=
  ∀ δ, p.legal δ → mask δ = mask β → δ = β

theorem rooted_unique (p : Panel G v Y l tones α) (k : p.legal β)
    (r : ∀ i ∈ l, ∃ j, Reach (cut G v).edge β i (Y j)) : unique_row p β := by
  intro δ t same
  funext i
  by_cases m : i ∈ l
  · obtain ⟨j,h⟩ := r i m
    have z := difference_path k.1 t.1 same h
    have at_root : δ (Y j) = β (Y j) :=
      (t.2 _ (.inr ⟨j,rfl⟩)).trans (k.2 _ (.inr ⟨j,rfl⟩)).symm
    unfold difference at z
    rw [at_root] at z
    exact Prod.ext (congrFun same i) (by
      cases x : (δ i).2 <;> cases y : (β i).2 <;> simp [x,y] at z ⊢)
  exact (t.2 _ (.inl m)).trans (k.2 _ (.inl m)).symm

theorem pair_bit (u : Color) :
    ∃ a b : Color, a.1 ≠ b.1 ∧ next_bit a = next_bit b ∧ (u = a ∨ u = b) := by
  refine ⟨u,(!u.1,!u.2),?_,?_,.inl rfl⟩
  · simp
  obtain ⟨a,b⟩ := u
  cases a <;> cases b <;> rfl

theorem to_reach (G : Graph V) (v : V) (Y : Seat → V) {a₀ b₀ : Color}
    (e : next_bit a₀ = next_bit b₀)
    (h : Link (cut G v).edge β a₀ b₀ i j) :
    Reach (cut G v).edge (step G v Y β) i j := by
  have k (i) (t : Two β a₀ b₀ i) : mask (step G v Y β) i = next_bit b₀ := by
    rw [(one_record _ _ _ _ _).1]
    rcases t with m|m <;> rw [m] <;> first | exact e | rfl
  induction h with
  | start => exact here _ _ _
  | @step a j h m t ih =>
    exact ih.step (.inl ⟨undirect m,(k _ h.ends).trans (k _ t).symm⟩) trivial

end Xinghan.Joint.Relay
