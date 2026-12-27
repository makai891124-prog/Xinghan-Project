import ThirteenAdCutTen

/-! 对正读数闭走，不能从自由 AD 子图中取一段来拼接。 -/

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

variable {es : List (Edge V)}

def Panel.openWord (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j k : K G v x l c) (fs : List (Face V)) (a b : V) :=
  P.wordStep j k fs a b ∧ ¬(Q.frame a).freeAD ∧ ¬(Q.frame b).freeAD

variable (run : AdRun P Q j p₀ q₀)


include run

theorem AdRun.open_or_zero (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (e : P.wordStep j k fs a b) :
    P.openWord Q j k fs a b ∨
    ((Q.frame a).freeAD ∧ (Q.frame b).freeAD ∧ Q.pulse a b = 0) := by
  obtain ⟨u,v,w,t,h,m⟩ := run.step_arc wall surf e
  by_cases s : (Q.frame a).freeAD
  · have r : (Q.frame b).freeAD := m ▸ t.ad_together (h.symm ▸ s)
    exact .inr ⟨s,r,Frame.no_free_turn (Q.frame_good a) (Q.frame_good b) s r⟩
  exact .inl ⟨e,s,fun r => s (h ▸ t.symm.ad_together (m.symm ▸ r))⟩

theorem AdRun.open_walk (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (t : Travel (P.wordStep j k fs) a b es) :
    ((Q.frame a).freeAD → lineSum Q.pulse es = 0) ∧
    (¬ (Q.frame a).freeAD → Travel (P.openWord Q j k fs) a b es) := by
  induction t with
  | here => exact ⟨fun _ => rfl,fun _ => .here _⟩
  | next e _ ih =>
    rcases run.open_or_zero wall surf e with o|⟨s,w,r⟩
    · exact ⟨fun u => (o.2.1 u).elim,fun _ => .next o (ih.2 o.2.2)⟩
    exact ⟨fun _ => by rw [line_cons,r,ih.1 w,Int.add_zero],fun n => (n s).elim⟩

theorem AdRun.lift (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs) :
    LiftFive (P.openWord Q j k fs) Q.pulse (fun u => (Q.frame u).fifth) P.markB := by
  constructor
  · rintro a b ⟨e,n,_⟩
    obtain ⟨u,v,w,t,h,m⟩ := run.step_arc wall surf e
    have g := run.no_gate wall surf e
    simp only [←h,←m] at g n
    simpa only [h,m,Panel.pulse,OneTick] using t.short g.1 g.2 n
  rintro a b ⟨e,_⟩
  obtain ⟨u,w,r⟩ := P.word_sites surf e
  exact P.bc_mark (.inl (wall.2.2 _ u).1) (.inl (wall.2.2 _ w).1) r

end Xinghan.Joint
