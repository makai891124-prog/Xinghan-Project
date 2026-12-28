import ThirteenViewsCopy

/-! 任意四种分组中至少三种能避开给定起点。故每份合法参考行都能补齐成四份。 -/

namespace Xinghan.Joint.Views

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
open Xinghan.Joint.Relay
open Xinghan.Joint.Completion (real_difference differ)
variable {p : Panel G v Y l tones α} {q : Panel G v Y l tones β}
variable {bad : ¬DoubleUse G v}

theorem group4.any (h : group4 p γ δ η θ) : four p := by
  have a := h.ab
  have b := h.ac
  have c := h.bc
  have d := h.da
  have e := h.db
  have f := h.dc
  by_cases m : mask α = mask γ
  · exact ⟨δ,η,θ,h.b,h.c,h.d,by grind only,by grind only,c,by grind only,e,f⟩
  by_cases n : mask α = mask δ
  · exact ⟨γ,η,θ,h.a,h.c,h.d,m,by grind only,b,by grind only,d,f⟩
  by_cases o : mask α = mask η
  · exact ⟨γ,δ,θ,h.a,h.b,h.d,m,n,a,by grind only,d,e⟩
  exact ⟨γ,δ,η,h.a,h.b,h.c,m,n,a,Ne.symm o,b.symm,c.symm⟩

theorem four_fix (h : four p) (q : Panel G v Y l tones β) : four q := by
  obtain ⟨γ,δ,η,a,b,c,d,e,f,g,i,j⟩ := h
  have w : group4 p α γ δ η :=
    ⟨⟨p.proper,fun _ _ => rfl⟩,a,b,c,d,e,f,g,i,j⟩
  exact (w.transfer q).any

def rich (G : Graph V) (v : V) (Y : Seat → V) (l : List V) :=
  (∃ α, Panel G v Y l tones α) ∧ ∀ α, ∀ p : Panel G v Y l tones α, four p

theorem rich_of (h : four p) : rich G v Y l := ⟨⟨α,p⟩,fun _ q => four_fix h q⟩

end Xinghan.Joint.Views
