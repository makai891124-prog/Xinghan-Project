import ThirteenPathSignal

/-! 将任意共边上的两个实际五步送入单行引理。 -/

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

theorem Panel.snap_single (P : Panel G v x l f c) (σ : Bits G v x l c) (a : V) :
    (P.snap σ a).single := by
  obtain ⟨s,t,u,w⟩ := P.snap_read σ a
  have ad : f A ≠ f D := fun e => nomatch P.chart.separate e
  have bc : f B ≠ f C := fun e => nomatch P.chart.separate e
  exact ⟨(P.snap_sub σ a).1,fun ⟨h,k⟩ => ad ((s.mp h).symm.trans (w.mp k)),
    fun ⟨h,k⟩ => bc ((t.mp h).symm.trans (u.mp k))⟩

theorem Panel.snap_ad (P : Panel G v x l f c) (σ : Bits G v x l c) (a : V) :
    (P.snap σ a).ad ↔ (P.frame a).ad :=
  Frame.subset_ad (P.frame_good a) (P.snap_sub σ a)

theorem Panel.free_on (P : Panel G v x l f c) (h : P.onBit k a) (g : (P.frame a).bc) :
    (P.frame a).mobileBC := by
  have t := P.frame_free.mp (show tag _ _ _ _ ≠ none from
    fun no => by unfold Panel.onBit at h; rw [h] at no; contradiction)
  exact t.resolve_left (fun v => (P.frame_good a).mp (.inl v.1) g)

theorem Panel.out_gate (Q : Panel G v x l f c') (out : Q.outBC m)
    (h : Q.onBit m a) : (Q.frame a).gateBC :=
  ⟨Q.free_on h (out a h).1,(out a h).2⟩

variable (run : AdRun P Q j p₀ q₀)

theorem AdRun.crossing (out : Q.outBC m)
    (ka : Q.onBit m a) (kb : Q.onBit m b) (ba : (P.frame a).bc)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a)
    (η : Bits G v x l c') :
    Frame.Crossing (P.snap (run.ι η) a) (P.snap (run.ι η) b) (P.snap (run.ι η) d)
      (Q.snap η a) (Q.snap η b) (Q.snap η d)
      (P.snap (run.κ η) a) (P.snap (run.κ η) b) (P.snap (run.κ η) d) := by
  have u := Q.out_gate out ka
  have z := Q.out_gate out kb
  exact ⟨P.snap_single _ _,P.snap_single _ _,P.snap_single _ _,P.snap_across _ ab,
    P.snap_across _ bd,P.snap_across _ da,
    P.snap_single _ _,P.snap_single _ _,P.snap_single _ _,P.snap_across _ ab,
    P.snap_across _ bd,P.snap_across _ da,
    (P.snap_ad _ _).trans (P.snap_ad _ _).symm,(P.snap_ad _ _).trans (P.snap_ad _ _).symm,
    P.snap_bc _ ba,P.snap_bc _ ba,Q.snap_bc _ (out a ka).1,Q.snap_bc _ (out b kb).1,
    (Q.snap_ad _ _).mpr (Q.local_mix ab bd da ⟨u.1,z.1⟩).1,
    Q.snap_trip η (Q.bc_no_root (out a ka).1) (Q.bc_no_root (out b kb).1)
      (Q.gate_neighbor z bd) ab bd da,
    P.snap_traverse (Q := Q) run.bad (run.go.1 η) ab bd da,
    Q.snap_traverse (Q := P) run.bad (run.go.2.1 η) ab bd da⟩
end Xinghan.Joint
