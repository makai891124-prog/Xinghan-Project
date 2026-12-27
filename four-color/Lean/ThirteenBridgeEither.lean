import ThirteenCoreResult

/-! 按两类边切开任意走法。若没有第三处换类点，必有一条单类走法。 -/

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

def cover (G : Graph V) (K A B : V → Prop) :=
  ∀ i j, G.edge i j → K i → K j → (A i ∧ A j) ∨ (B i ∧ B j)

theorem monochrome (p : Walk G.edge K a b) (ab : a ≠ b) (d : cover G K A B)
    (n : ∀ z, K z → A z → B z → z = a ∨ z = b) :
    Walk G.edge (fun i => K i ∧ A i) a b ∨ Walk G.edge (fun i => K i ∧ B i) a b := by
  let L := fun i => K i ∧ A i
  let R₀ := fun i => K i ∧ B i
  let done := Walk G.edge L a b ∨ Walk G.edge R₀ a b
  have aux {z} (w : Walk G.edge K a z) : done ∨ z = a ∨ Walk G.edge L a z ∨ Walk G.edge R₀ a z := by
    induction w with
    | start => exact .inr (.inl rfl)
    | @step i j p e k ih =>
      have g := p.ends
      have edge := d i j (undirect e) g k
      rcases ih with h|rfl|l|r
      · exact .inl h
      · rcases edge with t|t
        · exact .inr (.inr (.inl (.step (.start ⟨g,t.1⟩) e ⟨k,t.2⟩)))
        exact .inr (.inr (.inr (.step (.start ⟨g,t.1⟩) e ⟨k,t.2⟩)))
      · rcases edge with t|t
        · exact .inr (.inr (.inl (l.step e ⟨k,t.2⟩)))
        rcases n _ g l.ends.2 t.1 with rfl|rfl
        · exact .inr (.inr (.inr (.step (.start ⟨g,t.1⟩) e ⟨k,t.2⟩)))
        exact .inl (.inl l)
      rcases edge with t|t
      · rcases n _ g t.1 r.ends.2 with rfl|rfl
        · exact .inr (.inr (.inl (.step (.start ⟨g,t.1⟩) e ⟨k,t.2⟩)))
        exact .inl (.inr r)
      exact .inr (.inr (.inr (r.step e ⟨k,t.2⟩)))
  exact (aux p).elim id (fun r => r.resolve_left ab.symm)
end Xinghan.Joint.Bridge
