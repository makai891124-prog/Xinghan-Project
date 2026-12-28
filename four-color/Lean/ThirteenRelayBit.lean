import ThirteenRelayStep

/-! 顶点的一步记录有三个确定部分。第一位由旧色的两位异或决定，B 和 C 各有唯一来源。 -/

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

def next_bit (c : Color) := xor c.1 c.2

theorem bit_flip (t : Color) :
    next_bit (Kempe.flip (tones .A) (tones .C) t) = next_bit t ∧
    (Kempe.flip (tones .A) (tones .C) t = tones .B ↔ t = tones .B) ∧
    (Kempe.flip (tones .A) (tones .C) t = tones .D ↔ t = tones .D) := by
  obtain ⟨a,b⟩ := t
  cases a <;> cases b <;> simp [Kempe.flip,tones,next_bit]

theorem one_record (G : Graph V) (v : V) (Y : Seat → V) (α : V → Color) (i : V) :
    mask (step G v Y α) i = next_bit (α i) ∧
    (step G v Y α i = tones .C ↔ α i = tones .B) ∧
    (step G v Y α i = tones .B ↔ α i = tones .D) := by
  let a := Fixed.move G v Y .p tones α i
  have eq : mask (step G v Y α) i = next_bit a := rfl
  have b : step G v Y α i = tones .C ↔ a = tones .B :=
    ⟨fun e => retag_inj (e.trans (retag_ink .C).symm),fun e =>
      (congrArg retag e).trans (retag_ink .C)⟩
  have d : step G v Y α i = tones .B ↔ a = tones .D :=
    ⟨fun e => retag_inj (e.trans (retag_ink .B).symm),fun e =>
      (congrArg retag e).trans (retag_ink .B)⟩
  rw [eq,b,d]
  have event : a = α i ∨ a = Kempe.flip (tones .A) (tones .C) (α i) := by
    by_cases t : Fixed.Block G v Y .p tones α i
    · exact .inr (Kempe.paint_in t)
    exact .inl (Kempe.paint_out t)
  rcases event with k|k
  · simp [k]
  rw [k]
  exact bit_flip _

theorem two_records (G : Graph V) (v : V) (Y : Seat → V) (α : V → Color) (i : V) :
    step G v (roll Y) (step G v Y α) i = tones .C ↔ α i = tones .D :=
  (one_record _ _ _ _ _).2.1.trans (one_record _ _ _ _ _).2.2

end Xinghan.Joint.Relay
