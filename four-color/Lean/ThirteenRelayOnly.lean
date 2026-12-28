import ThirteenRelayPair

/-! 两份单独占组的读数不能落进有一对不同实现的那个分组。 -/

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

structure double_at (p : Panel G v Y l tones α) (δ η : V → Color) : Prop where
  left : δ ∈ p.space
  right : η ∈ p.space
  diff : δ ≠ η

theorem double_at.foreign (d : double_at p δ η)
    (u : unique_row p θ) : mask α ≠ mask θ := by
  intro e
  obtain ⟨s,i⟩ := p.space_spec.mp d.left
  obtain ⟨t,j⟩ := p.space_spec.mp d.right
  exact d.diff ((u δ s (i.trans e)).trans (u η t (j.trans e)).symm)

theorem double_at.small (d : double_at p δ η) (h : Trio p q r₀)
    (a : p.legal θ) (u : unique_row p θ) : mask θ = mask β ∨ mask θ = mask γ :=
  (h.covers _ a).resolve_left (d.foreign u).symm

theorem singleton_size (p : Panel G v Y l tones α) (q : Panel G v Y l tones β)
    (h : Same (lanePin Y l) α β) (u : unique_row p θ) (e : mask θ = mask β) :
    q.space.length = 1 := by
  have part : q.space ⊆ [θ] := by
    intro i m
    obtain ⟨g,t⟩ := p.close_space q h m
    exact List.mem_singleton.mpr (u _ g (t.trans e.symm))
  have b := q.space_nd.length_le_of_subset part
  have k := q.space_pos
  simp only [List.length_cons,List.length_nil] at b
  omega

theorem two_only {s : List (V → Color)} (h : s.length ≤ 2) (k : δ ∈ s)
    (m : η ∈ s) (d : δ ≠ η) (w : θ ∈ s) : θ = δ ∨ θ = η := by
  apply Classical.byContradiction
  intro t
  have n : [θ,δ,η].Nodup := by simp [not_or.mp t,d]
  have inc : [θ,δ,η] ⊆ s := by
    intro i a
    simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl <;> assumption
  have b := n.length_le_of_subset inc
  simp only [List.length_cons,List.length_nil] at b
  omega

end Xinghan.Joint.Relay
