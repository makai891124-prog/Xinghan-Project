import ThirteenAdSnap

/-! 外侧见证面有一个前后同色的实际第三点。 -/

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

theorem Panel.gate_neighbor (Q : Panel G v x l f c') (h : (Q.frame a).gateBC)
    (e : (cut G v).edge a b) : ¬(Q.frame b).root :=
  fun t => h.2 (((Q.frame_link e).2.2 (.inr h.1) (.inl t.2.1)).mpr t.1)

theorem Panel.bc_no_root (P : Panel G v x l f c) (h : (P.frame a).bc) :
    ¬(P.frame a).root := fun t => (P.frame_good a).mp t.2.1 h

theorem Panel.focus_no_root (P : Panel G v x l f c) (rel : P.adSign j p₀ q₀)
    (h : P.focus j d) : (P.frame d).ad ∧ ¬(P.frame d).root := by
  rcases h with ⟨on,_⟩|⟨t,s⟩
  · have k := (rel _ on).1
    have g := P.frame_good d
    have u := P.frame_free.mp (show tag _ _ _ _ ≠ none from
      fun no => by unfold Panel.onBit at on; rw [on] at no; contradiction)
    simp only [Frame.good,Frame.ad,Frame.root,Frame.bc] at *
    grind only
  exact ⟨t.1,fun r => s r.1⟩

variable (run : AdRun P Q j p₀ q₀)


theorem AdRun.focus_snap (h : P.focus j d) (η : Bits G v x l c') :
    P.snap (run.ι η) d = P.snap (run.κ η) d := by
  have same : P.start (run.ι η) d = P.start (run.κ η) d := by
    rcases h with ⟨on,s⟩|⟨t,_⟩
    · rw [P.at_tag on,P.row_eq run.h η,P.row_eq run.k η]
      exact (run.relation _ on).2.mpr s
    have u := P.ad_two (P.frame_ad.mp t.1) (run.ι η)
    have z := P.ad_two (P.frame_ad.mp t.1) (run.κ η)
    rcases u with m|m <;> rcases z with n|n
    · exact m.trans n.symm
    · exact (t.2 ⟨⟨_,m⟩,⟨_,n⟩⟩).elim
    · exact (t.2 ⟨⟨_,n⟩,⟨_,m⟩⟩).elim
    exact m.trans n.symm
  simp only [Panel.snap,Panel.lastPart,Panel.part,same]

theorem AdRun.turn (ha : (P.frame a).bc) (hb : (P.frame b).bc)
    (h : P.focus j d) (gate : (Q.frame a).gateBC)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a)
    (η : Bits G v x l c') :
    Frame.Turn (P.snap (run.ι η) a) (P.snap (run.ι η) b) (P.snap (run.ι η) d)
      (Q.snap η a) (Q.snap η b) (Q.snap η d) (P.snap (run.κ η) a) (P.snap (run.κ η) b) := by
  obtain ⟨g,s⟩ := P.focus_no_root run.relation h
  have a₀ := P.bc_no_root ha
  have b₀ := P.bc_no_root hb
  refine ⟨P.snap_trip _ a₀ b₀ s ab bd da,
    Q.snap_trip _ (fun r => gate.2 r.1) (Q.gate_neighbor gate ab)
      (Q.gate_neighbor gate ((cut G v).symm da)) ab bd da,?_,
    P.snap_traverse (Q := Q) run.bad (run.go.1 η) ab bd da,?_,
    P.snap_bc _ ha,P.snap_bc _ hb,P.snap_bc _ ha,P.snap_bc _ hb,
    (Frame.subset_ad (P.frame_good d) (P.snap_sub _ d)).mpr g⟩
  · rw [run.focus_snap h η]
    exact P.snap_trip _ a₀ b₀ s ab bd da
  rw [run.focus_snap h η]
  exact Q.snap_traverse (Q := P) run.bad (run.go.2.1 η) ab bd da

end Xinghan.Joint
