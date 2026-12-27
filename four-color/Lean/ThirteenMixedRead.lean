import ThirteenFan

/-!
# 只有一份同侧的对边

第一行的第三、四时刻，配合第二行在第一、四时刻的共同取值，
决定第二行传递量中的额外两单位应归到哪个端点。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time Clock Avoid Stamp Edge)
open Xinghan.ReturnOrder (Frozen)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}

theorem Setup.low_readable (P : Setup G v x l f c) (hs : P.live σ)
    (ab : P.collar i a b) (a0 : stamp (P.history σ a) 0) (a7 : stamp (P.history σ a) 7)
    (low : ¬ dimAt (stamp (P.history σ a))) :
    readableFace (stamp (P.history σ b)) (stamp (P.history σ a)) := by
  let U := stamp (P.history σ a)
  let V := stamp (P.history σ b)
  have g := (P.collar_clock hs ab).sparse
  have h := (P.collar_clock hs (P.collar_symm ab)).sparse
  have e := (P.collar_pair hs ab).2
  have a1 : ¬ U 1 := (g 0 a0).1
  have a2 : ¬ U 2 := (g 0 a0).2
  have a3 : ¬ U 3 := (not_or.mp low).1
  have a4 : ¬ U 4 := (not_or.mp low).2
  have a5 : ¬ U 5 := fun k => (g 5 k).2 a7
  have a6 : ¬ U 6 := fun k => (g 6 k).1 a7
  have b0 : ¬ V 0 := (P.collar_pair hs ab).1 0 a0
  have b7 : ¬ V 7 := (P.collar_pair hs ab).1 7 a7
  obtain ⟨b8,b9⟩ := P.collar_avoid hs (P.collar_symm ab)
  have m1 : (U 1 ∨ U 2 ∨ U 3) ∨ V 1 ∨ V 2 ∨ V 3 := e 1
  have m2 : (U 2 ∨ U 3 ∨ U 4) ∨ V 2 ∨ V 3 ∨ V 4 := e 2
  have m3 : (U 3 ∨ U 4 ∨ U 5) ∨ V 3 ∨ V 4 ∨ V 5 := e 3
  have m4 : (U 4 ∨ U 5 ∨ U 6) ∨ V 4 ∨ V 5 ∨ V 6 := e 4
  have n1 : V 1 → ¬ V 2 ∧ ¬ V 3 := h 1
  have n2 : V 2 → ¬ V 3 ∧ ¬ V 4 := h 2
  have n3 : V 3 → ¬ V 4 ∧ ¬ V 5 := h 3
  have n4 : V 4 → ¬ V 5 ∧ ¬ V 6 := h 4
  have n5 : V 5 → ¬ V 6 := fun k => (h 5 k).1
  change ¬ V 8 at b8
  change ¬ V 9 at b9
  change readableFace V U
  intro Y q w z s
  unfold checkWindows at w
  unfold turnsAt at s
  grind only

theorem pass_large {U V Y : Stamp} (high : dimAt U)
    (big : passNumber U Y - passNumber V Y = 2) :
    V 1 ∧ V 4 := by
  unfold passNumber winPulse unitOf at big
  unfold dimAt at high
  by_cases h : U 4 <;> grind only

/-- 第一行的低位置在第二行有且只有一个正单位。 -/
theorem pass_low_read {U V Y : Stamp} {q : Prop}
    (u0 : U 0) (u1 : ¬ U 1) (u2 : ¬ U 2) (u3 : ¬ U 3) (u4 : ¬ U 4) (u5 : ¬ U 5)
    (u7 : ¬ U 7) (u8 : ¬ U 8)
    (v0 : ¬ V 0) (v1 : V 1 → ¬ V 2 ∧ ¬ V 3) (v2 : V 2 → ¬ V 3 ∧ ¬ V 4)
    (v3 : V 3 → ¬ V 4) (v5 : ¬ V 5) (v6 : ¬ V 6) (v7 : V 7)
    (w : checkWindows V U Y) (s : turnsAt Y q) (gap : ¬ V 1 → q → Y 1)
    (n : V 3 ∨ V 4 ∨ V 5)
    (away : ¬ ((Y 3 ∨ Y 4) ↔ q)) :
    passNumber U Y - passNumber V Y = 1 := by
  unfold checkWindows at w
  unfold turnsAt at s
  simp only [passNumber,winPulse,unitOf,u1,u2,u3,u4,u5,v5,v6,not_false_eq_true,
    ite_false]
  by_cases a : q <;> grind only

end Xinghan.Joint
