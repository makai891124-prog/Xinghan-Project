import ThirteenPathEntry

/-! 把同属根区的 AD 边收成零步，沿中间分量仍有五级与一个二值读数。 -/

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

variable {θ : Bool}

variable {k : K G v x l c} {y : Joined V} {ts : List (Joined V)}

variable {m : K G v x l c'} {β γ : Bool}

variable {run : AdRun P Q j p₀ q₀} (line : AdLine run k m)
variable {η ρ : Bits G v x l c'}

noncomputable def Frame.rung (t : Frame) : Int :=
  if t.la then 0 else if t.ld then 1 else if t.lc then 4 else if t.bc then 2 else 3

theorem Frame.rung_range (t : Frame) : 0 ≤ t.rung ∧ t.rung < 5 := by
  unfold rung
  grind only

theorem Frame.rung_ad {t : Frame} (g : t.good) (h : t.ad) :
    t.rung = 0 ∧ t.la ∨ t.rung = 1 ∧ t.ld ∨ t.rung = 3 ∧ ¬t.perimeter := by
  have n := g.mp h
  simp only [rung,perimeter,anchoredAD,la,ld,lc,ad,bc] at *
  grind only

theorem Frame.rung_bc {t : Frame} (g : t.good) (h : t.bc) :
    t.rung = 2 ∨ t.rung = 4 := by
  simp only [rung,good,la,ld,ad,bc] at *
  grind only

theorem Frame.rung_root {t : Frame} (g : t.good) (h : t.root) : t.rung = 3 := by
  have := rung_ad g h.2.1
  simp only [la,ld,root] at *
  grind only

noncomputable def AdRun.signAt (run : AdRun P Q j p₀ q₀)
    (η : Bits G v x l c') (a : V) : Int :=
  unitOf (if (P.frame a).rung = 3 then ¬ run.parityAt η a else Q.start η a = f C)

def SameOrNext (r s p q : Int) :=
  (r = s ∧ p = q) ∨ ((r - s = 1 ∨ r - s = -1 ∨ r - s = 4 ∨ r - s = -4) ∧ OneTick (p-q))

theorem SameOrNext.symm {r s p q : Int} (h : SameOrNext r s p q) :
    SameOrNext s r q p := by
  simp only [SameOrNext,OneTick] at *
  omega

def Panel.corridor (P : Panel G v x l f c) (Q : Panel G v x l f c') (m : K G v x l c')
    (a b : V) :=
  Q.onBit m a ∧ Q.onBit m b ∧ SupportedStep (cut G v) (fun u => (P.frame u).ad) a b

theorem Panel.corridor_rev (h : P.corridor Q m a b) :
    P.corridor Q m b a := ⟨h.2.1,h.1,h.2.2.rev⟩

include line

theorem AdLine.opposite_C (η : Bits G v x l c') (h : P.corridor Q m a b) :
    Q.start η a = f C ↔ Q.start η b ≠ f C := by
  have v := Q.bc_two (Q.frame_bc.mp (line.out _ h.1).1) η
  have w := Q.bc_two (Q.frame_bc.mp (line.out _ h.2.1).1) η
  have n := (Q.space_spec.mp (Q.start_mem η)).1.1 _ _ h.2.2.1
  grind only

end Xinghan.Joint
