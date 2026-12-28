import ThirteenRelayRelay

/-! 同一条五边界上选择不同的参考行，不改变合法集合，也不改变下一处的合法集合。 -/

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

theorem singles.change (t : singles p θ ι) (h : p.legal = q.legal) : singles q θ ι := by
  obtain ⟨a,b,d,e,f⟩ := t
  unfold unique_row at e f
  rw [h] at a b e f
  exact ⟨a,b,d,e,f⟩

theorem relay.change {bad : ¬DoubleUse G v} (t : relay p bad δ η)
    (q : Panel G v Y l tones β) (h : Same (lanePin Y l) α β) : relay q bad δ η := by
  have eq := legal_eq p q h
  have next := legal_eq (next_panel p bad) (next_panel q bad) (next_legal p bad ⟨q.proper,h⟩).2
  refine ⟨eq ▸ t.ok,eq ▸ t.fine,t.sameD,t.diffC,t.together,t.forward.change next,?_⟩
  intro θ ι z ξ m
  exact t.rest _ _ (z.change eq.symm) ξ (eq.symm ▸ m)

theorem relay_of_trio (h : Trio p q r₀) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (k : TriangleSpan (cut G v).edge) :
    ∃ δ η, relay p bad δ η := by
  rcases h.three_BC bad m k with a|a|a
  · exact make_relay h bad m a
  · obtain ⟨δ,η,t⟩ := make_relay h.rot bad m a
    exact ⟨δ,η,t.change p (fun i v => (h.ab i v).symm)⟩
  obtain ⟨δ,η,t⟩ := make_relay h.rot.rot bad m a
  exact ⟨δ,η,t.change p (fun i v => (h.ac i v).symm)⟩

end Xinghan.Joint.Relay
