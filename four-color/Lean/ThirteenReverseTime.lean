import ThirteenReverseRows

/-! 直接读出实际第九帧。没有预先指定十步前后其他位的对应。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)

variable {S : List (V → Color)}


variable {η : Bits G v x l c'}

theorem Panel.prior_time (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (h : Q.live η) (close : Q.half η = P.start σ) (mem : u ∈ l) :
    P.backOne σ u = f (Shadow.rev (Q.history η u 4)) := by
  have z := valid (pin := lanePin x l) Q.proper η
  have old := (P.space_spec.mp (P.start_mem σ)).2
  have step := Q.step_four h mem
  have hit : Fixed.runHit G v x f (Q.start η) 4 u ↔ P.fromR u := by
    rw [last_support (c := Q.start η) Q.wheel Q.finite z.1 (Twin.chart_of_same Q.chart z.2.1) Q.pair h.1]
    change Walk (cut G v).edge (fun y => y ∈ l ∧ mask (Q.half η) y ≠ (f B).1) (x r) u ↔ _
    rw [close,old]
    rfl
  have ink := Q.read_five (u := u) h
  rw [close] at ink
  by_cases k : P.fromR u
  · rw [P.back_one_hit σ k,← ink]
    rcases Roles.touched step (hit.mpr k) with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b,Kempe.flip_right]
      rfl
    rw [a,b,Kempe.flip_left]
    rfl
  have no : ¬ Fixed.runHit G v x f (Q.start η) 4 u := fun e => k (hit.mp e)
  have r : Q.history η u 5 = Shadow.rev (Q.history η u 4) := by
    simpa [Roles.Step,no] using step
  rw [P.back_one_miss σ k,← ink,r]

theorem Panel.before_last_pair (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (h : Q.live η) (close : Q.half η = P.start σ) (mem : u ∈ l) :
    Two (Fixed.run5 G v x f (Q.start η) 3)
      (Fixed.paletteAt f 3 A) (Fixed.paletteAt f 3 C) u ↔
    Two (P.backOne σ) (f D) (f B) u := by
  have z := valid (pin := lanePin x l) Q.proper η
  have ch := Twin.chart_of_same Q.chart z.2.1
  have c := h.1.chart Q.wheel z.1 ch (n := 3) (by decide)
  have step : Roles.Step (Q.history η u 3) (Q.history η u 4)
      (Fixed.runHit G v x f (Q.start η) 3 u) := Fixed.role5_step Q.wheel z.1 ch h.1 u 3 (by decide)
  have w : Fixed.paletteAt f 3 (Q.history η u 3) = Fixed.run5 G v x f (Q.start η) 3 u :=
    Q.history_ink h 3 (by decide) u
  have k := last_change_side step
  unfold Two
  rw [← w,P.prior_time Q h close mem]
  have iff₁ {i j} : Fixed.paletteAt f 3 i = Fixed.paletteAt f 3 j ↔ i = j :=
    ⟨fun e => c.separate e,congrArg _⟩
  have iff₂ {i j} : f i = f j ↔ i = j := ⟨fun e => P.chart.separate e,congrArg _⟩
  rw [iff₁,iff₁,iff₂,iff₂,k]
  cases Q.history η u 4 <;> simp [Shadow.rev]

end Xinghan.Joint
