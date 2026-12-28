import ThirteenRelayBad

/-! 三次连续起读中至少一处有四种分组。比较的是同一张图的三个边界条件，不要求三份见证属于一条完整回返轨道。 -/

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

def four (p : Panel G v Y l tones α) :=
  ∃ β γ δ, p.legal β ∧ p.legal γ ∧ p.legal δ ∧
    mask α ≠ mask β ∧ mask α ≠ mask γ ∧ mask β ≠ mask γ ∧
    mask δ ≠ mask α ∧ mask δ ≠ mask β ∧ mask δ ≠ mask γ

theorem narrow (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (k : TriangleSpan (cut G v).edge)
    (n : ¬four p) : ∃ δ η, relay p bad δ η := by
  obtain ⟨β,γ,t,z,a,b,d,e,f⟩ :=
    three_masks p.wheel p.finite p.proper p.chart p.pair m bad
  let q := Completion.other_panel p (β := β) ⟨t,a⟩
  let r := Completion.other_panel p (β := γ) ⟨z,b⟩
  have h : Trio p q r := by
    refine ⟨a,b,d.symm,e.symm,f.symm,?_⟩
    intro δ v
    apply Classical.byContradiction
    intro no
    exact n ⟨β,γ,δ,⟨t,a⟩,⟨z,b⟩,v,d.symm,e.symm,f.symm,
      (not_or.mp no).1,not_or.mp (not_or.mp no).2⟩
  exact relay_of_trio h bad m k

theorem roll_table (m : Surface G.edge Y ts) : Surface G.edge (roll Y) ts :=
  Completion.same_surface (Completion.rotated Y .s) m

theorem one_in_three (p : Panel G v Y l tones α) (bad : ¬DoubleUse G v)
    (m : Surface (cut G v).edge Y ts) (k : TriangleSpan (cut G v).edge) :
    four p ∨ four (next_panel p bad) ∨ four (next_panel (next_panel p bad) bad) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨a,h⟩ := not_or.mp no
  obtain ⟨b,c⟩ := not_or.mp h
  obtain ⟨_,_,f⟩ := narrow p bad m k a
  obtain ⟨_,_,g⟩ := narrow _ bad (roll_table m) k b
  obtain ⟨_,_,t⟩ := narrow _ bad (roll_table (roll_table m)) k c
  exact three_impossible f g t

end Xinghan.Joint.Relay
