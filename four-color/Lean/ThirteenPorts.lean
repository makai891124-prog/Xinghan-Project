import ThirteenPassage
import ThirteenSharp

/-!
# 保留两个方向共四列，不要求索引相同

P 块用出发列 φ 和到达列 ψ，Q 块用出发列 χ 和到达列 ζ。
每条时间关系都只在同一次五步过程中使用。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube Stuck5 runRole runHit paletteAt)
open Xinghan.Twin (K)
open Xinghan.Ten (border Time Follows)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {M N S : List (V → Color)} {p₁ p₂ : V → Color}


variable {I J H L : Type}
variable {φ : I → Bits G v x l c} {ψ : J → Bits G v x l c}
variable {χ : H → Bits G v x l c'} {ζ : L → Bits G v x l c'}

def Panel.port (P : Panel G v x l f c)
    (φ : I → Bits G v x l c) (ψ : J → Bits G v x l c) (a : V) :=
  (P.frame a).columns (P.part φ a) (P.part ψ a)

def Panel.meetAt (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (φ : I → Bits G v x l c) (ψ : J → Bits G v x l c)
    (χ : H → Bits G v x l c') (ζ : L → Bits G v x l c') (a : V) : Passage :=
  ⟨P.port φ ψ a,Q.port χ ζ a⟩

def Panel.fourColumns (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (φ : I → Bits G v x l c) (ψ : J → Bits G v x l c)
    (χ : H → Bits G v x l c') (ζ : L → Bits G v x l c') :=
  P.takeoff Q (P.part φ) ∧ P.land Q (Q.lastPart ζ) ∧
  Q.takeoff P (Q.part χ) ∧ Q.land P (P.lastPart ψ)

def Panel.dominates (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (φ : I → Bits G v x l c) (ψ : J → Bits G v x l c)
    (χ : H → Bits G v x l c') (ζ : L → Bits G v x l c') :=
  ∀ a ∈ l, (P.port φ ψ a).wideOut ∧ (Q.port χ ζ a).wideIn

variable [Nonempty I] [Nonempty J] [Nonempty H] [Nonempty L]

omit [Nonempty J] in
theorem Panel.port_out (P : Panel G v x l f c)
    (φ : I → Bits G v x l c) (ψ : J → Bits G v x l c) (a : V) :
    let u := P.port φ ψ a
    (u.atD ↔ (P.part φ a).d) ∧ (u.nonD ↔ (P.part φ a).nonD) ∧
    (u.ac ↔ (P.part φ a).ac) ∧ (u.bd ↔ (P.part φ a).bd) ∧ (u.low ∨ u.high) :=
  Frame.columns_out (P.frame_good a) (P.part_sub φ a)

omit [Nonempty I] in
theorem Panel.port_in (P : Panel G v x l f c)
    (φ : I → Bits G v x l c) (ψ : J → Bits G v x l c) (a : V) :
    let u := P.port φ ψ a
    (u.prevC ↔ (P.lastPart ψ a).prevC) ∧ (u.prevNonC ↔ (P.lastPart ψ a).prevNonC) ∧
    (u.prevBC ↔ (P.lastPart ψ a).prevBC) ∧ (u.prevAD ↔ (P.lastPart ψ a).prevAD) ∧
    (u.backL ∨ u.backH) :=
  Frame.columns_back (P.frame_good a) (P.part_sub ψ a)

theorem Panel.port_overlap (P : Panel G v x l f c)
    (w : (P.port φ ψ a).wideOut ∨ (P.port φ ψ a).wideIn) : (P.port φ ψ a).overlap := by
  have k := (P.port_out φ ψ a).2.2.2.2
  have m := (P.port_in φ ψ a).2.2.2.2
  unfold Window.wideOut Window.wideIn at w
  unfold Window.overlap
  grind only

theorem Panel.port_link (P : Panel G v x l f c) (φ : I → Bits G v x l c)
    (ψ : J → Bits G v x l c) (e : (cut G v).edge a b) : (P.port φ ψ a).link (P.port φ ψ b) :=
  Frame.link_cols (P.frame_good a) (P.frame_good b) (P.part_sub φ a) (P.part_sub ψ a)
    (P.part_sub φ b) (P.part_sub ψ b) (P.part_link φ e) (P.part_link ψ e) (P.frame_link e)

omit [Nonempty I] [Nonempty J] in
theorem Panel.port_mixed (P : Panel G v x l f c)
    (φ : I → Bits G v x l c) (ψ : J → Bits G v x l c)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    Window.mixed (P.port φ ψ a) (P.port φ ψ b) (P.port φ ψ d) := by
  have m := P.frame_mixed ab bd da
  have g := P.frame_good a
  have j := P.frame_good b
  have k := P.frame_good d
  simp only [port,Frame.mixed,Window.mixed,Frame.columns,Frame.good] at *
  grind only

end Xinghan.Joint
