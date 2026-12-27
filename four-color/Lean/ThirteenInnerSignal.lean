import ThirteenInnerChoice

/-! 一个中间点的两种颜色分别约束出发和返回，目标都是同一物理端点的 B。 -/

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

theorem Panel.snap_a_of_la (P : Panel G v x l f c) (σ : Bits G v x l c)
    (h : (P.frame a).la) : (P.snap σ a).a := by
  have s := P.snap_sub σ a
  have g := P.frame_good a
  simp only [Frame.subset,Frame.good,Frame.la,Frame.ad,Frame.bc] at *
  grind only

theorem Panel.snap_d_of_ld (P : Panel G v x l f c) (σ : Bits G v x l c)
    (h : (P.frame a).ld) : (P.snap σ a).d := by
  have s := P.snap_sub σ a
  have g := P.frame_good a
  simp only [Frame.subset,Frame.good,Frame.ld,Frame.ad,Frame.bc] at *
  grind only

variable (run : AdRun P Q j p₀ q₀)


theorem AdRun.signal_cases (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (h : P.innerFace Q j k fs a b d) :
    ((∀ η, P.start (run.ι η) d = f A) ∧
      (∀ η, Q.start η d = f C → P.start (run.ι η) a = f B) ∧
      (∀ η, Q.start η d = f B → P.start (run.κ η) a = f B)) ∨
    ((∀ η, P.start (run.ι η) d = f D) ∧
      (∀ η, Q.start η d = f B → P.start (run.ι η) a = f B) ∧
      (∀ η, Q.start η d = f C → P.start (run.κ η) a = f B)) := by
  have gate := run.inside_gate wall surf h
  obtain ⟨t,ka,kb,inD,la,ld⟩ := h
  obtain ⟨ba,ad,db⟩ := inner_edges surf t
  have ab := (cut G v).symm ba
  have bd := (cut G v).symm db
  have da := (cut G v).symm ad
  have ha : (P.frame a).bc := .inl (wall.2.2 _ ka).1
  have hb : (P.frame b).bc := .inl (wall.2.2 _ kb).1
  have ra := P.bc_no_root ha
  have rb := P.bc_no_root hb
  have check (η : Bits G v x l c') := Frame.inner_row
    (P.snap_solo (run.ι η) ra) (P.snap_solo (run.ι η) rb)
    (P.snap_solo (run.κ η) ra) (P.snap_solo (run.κ η) rb)
    (P.snap_across _ ab) (P.snap_across _ ab)
    (P.snap_bc _ ha) (P.snap_bc _ hb) (P.snap_bc _ ha) (P.snap_bc _ hb)
    (Q.snap_solo η (Q.gate_neighbor gate da)) (Q.snap_solo η (Q.gate_neighbor gate db))
    (Q.snap_solo η (show ¬(Q.frame d).root from fun s => gate.2 s.1))
    (Q.snap_a_of_la _ la) (Q.snap_d_of_ld _ ld)
    (P.snap_traverse (Q := Q) run.bad (run.go.1 η) ab bd da)
    (Q.snap_traverse (Q := P) run.bad (run.go.2.1 η) ab bd da)
  rcases run.inner_choice inD with x|x
  · have u (η) := (check η).1 (x η).1 (x η).2
    exact .inl ⟨fun η => (P.snap_read _ d).1.mp (x η).1,
      fun η c => (P.snap_read _ a).2.1.mp ((u η).1 ((Q.snap_read _ d).2.2.1.mpr c)),
      fun η b => (P.snap_read _ a).2.1.mp ((u η).2 ((Q.snap_read _ d).2.1.mpr b))⟩
  have u (η) := (check η).2 (x η).1 (x η).2
  exact .inr ⟨fun η => (P.snap_read _ d).2.2.2.mp (x η).1,
    fun η b => (P.snap_read _ a).2.1.mp ((u η).1 ((Q.snap_read _ d).2.1.mpr b)),
    fun η c => (P.snap_read _ a).2.1.mp ((u η).2 ((Q.snap_read _ d).2.2.1.mpr c))⟩

theorem AdRun.signal (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (h : P.innerFace Q j k fs a b d) :
    ∃ u z, u ≠ z ∧ Q.can d u ∧ Q.can d z ∧
      (∀ η, Q.start η d = f u → P.start (run.ι η) a = f B) ∧
      (∀ η, Q.start η d = f z → P.start (run.κ η) a = f B) := by
  have gate := run.inside_gate wall surf h
  rcases run.signal_cases wall surf h with ⟨_,a,b⟩|⟨_,a,b⟩
  · exact ⟨C,B,by decide,gate.1.2,gate.1.1,a,b⟩
  exact ⟨B,C,by decide,gate.1.1,gate.1.2,a,b⟩
end Xinghan.Joint
