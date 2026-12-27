import ThirteenEraseFaint

/-!
# 原始读数按绝对值与出现方向记账

c n true 是 |U|=n 且初色 D 指向初色 A 的次数，false 取反向。
下面的线性关系对逐项、拼接和反向使用同一表达式。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface Integrates)
open Xinghan.Ten (stamp Time Edge)
open Xinghan.ReturnOrder (Frozen)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}


open Xinghan.Ten (Face)

def RawSheet (r h k a b d e : Int) (c : Nat → Bool → Int) : Prop :=
  2 * (c 0 true - c 0 false) = h - k ∧
  2 * (c 4 true - c 4 false) = h + 2 * (a - b) + k ∧
  c 2 true = d ∧ c 2 false = e ∧ b ≤ c 0 true ∧ a ≤ c 0 false ∧
  0 ≤ c 4 true ∧ 0 ≤ c 4 false ∧
  r = c 0 true + c 0 false + c 2 true + c 2 false + c 4 true + c 4 false

theorem RawSheet.add {r h k a b d e r' h' k' a' b' d' e' : Int}
    {c c' : Nat → Bool → Int} (s : RawSheet r h k a b d e c)
    (t : RawSheet r' h' k' a' b' d' e' c') :
    RawSheet (r+r') (h+h') (k+k') (a+a') (b+b') (d+d') (e+e') (fun n q => c n q + c' n q) := by
  simp only [RawSheet] at *
  omega

theorem RawSheet.reverse {r h k a b d e : Int} {c : Nat → Bool → Int}
    (s : RawSheet r h k a b d e c) :
    RawSheet r (-h) (-k) b a e d (fun n q => c n (!q)) := by
  simp only [RawSheet,Bool.not_true,Bool.not_false] at *
  omega

noncomputable def Setup.rawTick (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (n : Nat) (q : Bool) (y a b : V) : Int :=
  unitOf (¬ P.sharedAD σ τ a ∧ (P.slotRead σ τ false y a b).natAbs = n ∧
    stamp (P.history σ (if q then a else b)) 0)

noncomputable def Setup.rawPot (P : Setup G v x l f c) (σ τ : Bits G v x l c) (a : V) : Int :=
  P.sharedPot σ τ a - unitOf (P.faintA σ τ a)

def Setup.book (P : Setup G v x l f c) (σ τ : Bits G v x l c) (y a b : V) : Prop :=
  RawSheet (unitOf (¬ P.sharedAD σ τ a)) (P.rawPot σ τ a - P.rawPot σ τ b)
    (P.kept σ τ (P.faint σ τ) y a b)
    (unitOf (P.faintA σ τ a)) (unitOf (P.faintA σ τ b))
    (unitOf (P.faintD σ τ a)) (unitOf (P.faintD σ τ b))
    (fun n q => P.rawTick σ τ n q y a b)

theorem Setup.reverse_book (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (ab : P.collar i a b) (r : P.book σ τ y b a) : P.book σ τ y a b := by
  have k : P.kept σ τ (P.faint σ τ) y a b = - P.kept σ τ (P.faint σ τ) y b a := by
    simp only [Setup.kept,P.old_swap hs ht ab,show (P.faint σ τ a ∨ P.faint σ τ b) ↔ (P.faint σ τ b ∨ P.faint σ τ a) from or_comm]
    split <;> omega
  have tick : (fun n q => P.rawTick σ τ n q y a b) =
      (fun n q => P.rawTick σ τ n (!q) y b a) := by
    funext n q
    cases q <;> simp [Setup.rawTick,P.slot_swap hs ht ab,P.shared_iff hs ht ab]
  unfold Setup.book
  rw [tick,k,show P.rawPot σ τ a - P.rawPot σ τ b = -(P.rawPot σ τ b - P.rawPot σ τ a) by
    omega,P.shared_iff hs ht ab]
  exact RawSheet.reverse r

end Xinghan.Joint
