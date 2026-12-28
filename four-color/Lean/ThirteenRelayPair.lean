import ThirteenRelayHalf

/-! 同一张图上只翻动一个 BC 自由分量。D 的点集不动，至少一个实点的 C 判定改变。 -/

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

def dye_set (α : V → Color) (j : Ink) := fun i => α i = tones j

theorem different_c {a b : Color} (t : a.1 = true) (u : b.1 = true) (n : a ≠ b) :
    ¬ (a = tones .C ↔ b = tones .C) := by
  obtain ⟨i,j⟩ := a
  obtain ⟨x,y⟩ := b
  change i = true at t
  change x = true at u
  subst i x
  cases j <;> cases y <;> simp [tones] at n ⊢

theorem choose_two (p : Panel G v Y l tones α) {j : Twin.K G v Y l α}
    (m : p.onBit j a) (out : p.outBC j) :
    ∃ δ η, δ ∈ p.space ∧ η ∈ p.space ∧ dye_set δ .D = dye_set η .D ∧
      dye_set δ .C ≠ dye_set η .C := by
  let σ : Bits G v Y l α := fun _ => false
  let τ := toggleAt j σ
  have bit (i : V) (e : p.onBit j i) (s : Bits G v Y l α) :
      (p.start s i).1 = true :=
    (congrFun (p.space_spec.mp (p.start_mem s)).2 i).trans (p.frame_bc.mp (out _ e).1)
  refine ⟨p.start σ,p.start τ,p.start_mem _,p.start_mem _,?_,?_⟩
  · funext i
    by_cases k : p.onBit j i
    · have neq (s : Bits G v Y l α) : p.start s i ≠ tones .D := by
        intro t
        have h := bit i k s
        rw [t] at h
        contradiction
      exact propext (iff_of_false (neq σ) (neq τ))
    have eq : p.start σ i = p.start τ i :=
      Classical.byContradiction fun t => k ((p.flip_at_tag _ _ _).mp t)
    rw [dye_set,dye_set,eq]
  intro h
  exact different_c (bit a m σ) (bit a m τ) ((p.flip_at_tag _ _ _).mpr m)
    (Iff.of_eq (congrFun h a))

theorem relay_c (G : Graph V) (v : V) (Y : Seat → V)
    (h : dye_set α .D = dye_set β .D) :
    dye_set (step G v (roll Y) (step G v Y α)) .C =
      dye_set (step G v (roll Y) (step G v Y β)) .C := by
  funext i
  exact propext ((two_records _ _ _ _ _).trans
    ((Iff.of_eq (congrFun h i)).trans (two_records _ _ _ _ _).symm))

end Xinghan.Joint.Relay
