import ThirteenAdTurn

/-! 第二个端点只有三类邻接可能。各自给出一个整半批的单向蕴含。 -/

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

theorem Panel.snap_bd_of_d (Q : Panel G v x l f c') (η : Bits G v x l c')
    (h : (Q.frame b).ld) : (Q.snap η b).bd := by
  have s := Q.snap_sub η b
  have g := Q.frame_good b
  simp only [Frame.subset,Frame.good,Frame.ld,Frame.ad,Frame.bc,Frame.bd] at *
  grind only

theorem Panel.snap_ac_of_a (Q : Panel G v x l f c') (η : Bits G v x l c')
    (h : (Q.frame b).la) : (Q.snap η b).ac := by
  have s := Q.snap_sub η b
  have g := Q.frame_good b
  simp only [Frame.subset,Frame.good,Frame.la,Frame.ad,Frame.bc,Frame.ac] at *
  grind only

variable (run : AdRun P Q j p₀ q₀)


def AdRun.latch (a : V) : Prop :=
  (∀ η, Q.start η a = f C → P.start (run.ι η) a = f B ∧ P.start (run.κ η) a = f B) ∨
  (∀ η, Q.start η a = f B → P.start (run.ι η) a = f C ∧ P.start (run.κ η) a = f C)

theorem AdRun.gate_latch (ha : (P.frame a).bc) (hb : (P.frame b).bc)
    (h : P.focus j d) (gate : (Q.frame a).gateBC)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a)
    (opts : (Q.frame b).gateBC ∨ (Q.frame b).la ∨ (Q.frame b).ld) : run.latch a := by
  have turn := run.turn ha hb h gate ab bd da
  rcases opts with m|m|m
  · left
    intro η t
    have u := turn η
    have x := (Q.snap_read η a).2.2.1.mpr t
    have z := (u.middle.left.2 (.inr x) (Q.snap_bc η (.inl m.1.1))).2.mp x
    exact (u.oppose.1 x (.inl z)).imp
      (P.snap_read _ a).2.1.mp (P.snap_read _ a).2.1.mp
  · right
    intro η t
    have x := (Q.snap_read η a).2.1.mpr t
    exact ((turn η).oppose.2 x (Q.snap_ac_of_a η m)).imp
      (P.snap_read _ a).2.2.1.mp (P.snap_read _ a).2.2.1.mp
  left
  intro η t
  have x := (Q.snap_read η a).2.2.1.mpr t
  exact ((turn η).oppose.1 x (Q.snap_bd_of_d η m)).imp
    (P.snap_read _ a).2.1.mp (P.snap_read _ a).2.1.mp

theorem AdRun.word_latch (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (e : P.wordStep j k fs a b) :
    ((Q.frame a).gateBC → run.latch a) ∧ ((Q.frame b).gateBC → run.latch b) := by
  obtain ⟨l,r,d,hit,t⟩ := P.word_mem.mp e
  obtain ⟨ab,bd,da⟩ := edges_of_cyclic surf t
  obtain ⟨θ,m⟩ := run.face_arc wall ab bd da l r hit
  have u : (P.frame a).bc := .inl (wall.2.2 _ l).1
  have w : (P.frame b).bc := .inl (wall.2.2 _ r).1
  exact ⟨fun g => run.gate_latch u w hit g ab bd da (m.out_neighbor g),
    fun g => run.gate_latch w u hit g ((cut G v).symm ab) ((cut G v).symm da)
      ((cut G v).symm bd) (m.symm.out_neighbor g)⟩

end Xinghan.Joint
