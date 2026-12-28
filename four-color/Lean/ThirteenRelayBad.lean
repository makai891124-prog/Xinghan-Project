import ThirteenRelayHome

/-! 若连续三个位置都提供这样的一对，前两步推出末端两份实现的 C 集相同，末端本身则要求它们不同。 -/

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

variable {bad : ¬DoubleUse G v}

theorem relay.avoid (h : relay p bad δ η) (u : unique_row p θ) :
    mask θ ≠ mask δ := by
  intro e
  have a := u δ h.ok e.symm
  have b := u η h.fine (h.together.symm.trans e.symm)
  exact h.ne (a.trans b.symm)

theorem relay.outside (h : relay p bad δ η) (u : unique_row p θ) :
    θ ≠ δ ∧ θ ≠ η := by
  have m := h.avoid u
  exact ⟨fun e => m (congrArg mask e),fun e => m ((congrArg mask e).trans h.together.symm)⟩

theorem relay.rest_c (h : relay p bad δ η) (t : singles p θ ι)
    {ξ ζ : V → Color} (n : ξ ≠ ζ) (k : p.legal ξ) (l : p.legal ζ)
    (a : ξ ≠ θ ∧ ξ ≠ ι) (b : ζ ≠ θ ∧ ζ ≠ ι) :
    dye_set ξ .C ≠ dye_set ζ .C := by
  rcases h.rest _ _ t _ k a.1 a.2 with rfl|rfl <;>
    rcases h.rest _ _ t _ l b.1 b.2 with rfl|rfl
  · exact (n rfl).elim
  · exact h.diffC
  · exact h.diffC.symm
  exact (n rfl).elim

theorem three_impossible {ξ ζ : V → Color} (a : relay p bad δ η)
    (b : relay (next_panel p bad) bad θ ι)
    (c : relay (next_panel (next_panel p bad) bad) bad ξ ζ) : False := by
  have x := b.outside a.forward.only
  have y := b.outside a.forward.alone
  have inj := step_inj G v (roll Y)
  exact c.rest_c b.forward (fun e => a.forward.diff (inj e))
    (next_legal _ bad a.forward.ok) (next_legal _ bad a.forward.fine)
    ⟨fun e => x.1 (inj e),fun e => x.2 (inj e)⟩
    ⟨fun e => y.1 (inj e),fun e => y.2 (inj e)⟩ (relay_c _ _ _ a.sameD)

end Xinghan.Joint.Relay
