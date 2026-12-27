import ThirteenAdCircle

/-! 在同一个物理圈上，两种初始极性都遇到 C 到 A 和 D 到 B。 -/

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

theorem Frame.fifth_range (x : Frame) : 0 ≤ x.fifth ∧ x.fifth < 5 := by
  unfold fifth
  grind only

theorem Frame.read_four {x y : Frame} (a : x.fifth = 4) (b : y.fifth = 0) :
    x.lc ∧ y.la := by
  unfold fifth at *
  grind only

theorem Frame.read_one {x y : Frame} (a : x.fifth = 1) (b : y.fifth = 2)
    (h : x.neighbors y) : x.ld ∧ y.lb := by
  unfold fifth at a b
  unfold neighbors at h
  grind only

theorem Panel.dial_read (P : Panel G v x l f c) (Q : Panel G v x l f c')
    {r : Int} (e : (P.dial Q a - r) % 10 = 0) :
    (Q.frame a).fifth = r % 5 ∧ P.markB a = r % 2 := by
  have v := (Q.frame a).fifth_range
  have t : P.markB a = 0 ∨ P.markB a = 1 := by
    unfold markB unitOf
    split <;> simp
  simp only [dial,liftTen,raiseBy] at e
  omega

def Panel.readsOn (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (j k : K G v x l c) (fs : List (Face V)) (es : List (Edge V)) (t : Int)
    (X Y : Frame → Prop) :=
  ∃ u z, (u,z) ∈ es ∧ P.openWord Q j k fs u z ∧
    P.markB u = t ∧ P.markB z = 1 - t ∧ X (Q.frame u) ∧ Y (Q.frame z)

variable (run : AdRun P Q j p₀ q₀)


variable {es : List (Edge V)}

include run in
theorem AdRun.address (wall : P.wallBC j k) (surf : Surface (cut G v).edge x fs)
    (h : P.LongTurn Q j k fs es) (t : Int) (s : t = 0 ∨ t = 1) :
    P.readsOn Q j k fs es t Frame.lc Frame.la ∧
    P.readsOn Q j k fs es t Frame.ld Frame.lb := by
  constructor
  · obtain ⟨u,z,m,e,l,r,_⟩ := h.hit (4 + 5*t)
    obtain ⟨i,j⟩ := P.dial_read Q l
    rw [Int.sub_sub] at r
    obtain ⟨p,q⟩ := P.dial_read Q r
    exact ⟨u,z,m,e,by omega,by omega,Frame.read_four (by omega) (by omega)⟩
  obtain ⟨u,z,m,e,l,r,_⟩ := h.hit (6 + 5*t)
  obtain ⟨i,j⟩ := P.dial_read Q l
  rw [Int.sub_sub] at r
  obtain ⟨p,q⟩ := P.dial_read Q r
  obtain ⟨x,y,w,v,ex,ey⟩ := run.step_arc wall surf e.1
  have hv := v.neighbors (show ¬y.mid.gateBC from ey.symm ▸ (run.no_gate wall surf e.1).2)
  rw [ex,ey] at hv
  exact ⟨u,z,m,e,by omega,by omega,Frame.read_one (by omega) (by omega) hv⟩

end Xinghan.Joint
