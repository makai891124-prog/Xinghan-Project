import ThirteenAdSolo

/-! 只取同一个真实输入，令三个顶点同时读出这一行。 -/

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

def Panel.snap (P : Panel G v x l f c) (σ : Bits G v x l c) (a : V) : Frame :=
  P.lastPart (fun _ : Unit => σ) a

theorem Panel.snap_read (P : Panel G v x l f c) (σ : Bits G v x l c) (a : V) :
    ((P.snap σ a).a ↔ P.start σ a = f A) ∧ ((P.snap σ a).b ↔ P.start σ a = f B) ∧
    ((P.snap σ a).c ↔ P.start σ a = f C) ∧ ((P.snap σ a).d ↔ P.start σ a = f D) := by
  simp [snap,lastPart,Frame.tint,part]

theorem Panel.snap_sub (P : Panel G v x l f c) (σ : Bits G v x l c) (a : V) :
    (P.snap σ a).subset (P.frame a) :=
  P.part_sub (fun _ : Unit => σ) a

theorem Panel.snap_solo (P : Panel G v x l f c) (σ : Bits G v x l c)
    (n : ¬ (P.frame a).root) : (P.snap σ a).solo := by
  obtain ⟨s,t,u,w⟩ := P.snap_read σ a
  have ad : f A ≠ f D := fun e => nomatch P.chart.separate e
  have bc : f B ≠ f C := fun e => nomatch P.chart.separate e
  exact ⟨(P.snap_sub σ a).1,fun ⟨h,k⟩ => ad ((s.mp h).symm.trans (w.mp k)),
    fun ⟨h,k⟩ => bc ((t.mp h).symm.trans (u.mp k)),fun q => n q.1⟩

theorem Panel.snap_across (P : Panel G v x l f c) (σ : Bits G v x l c)
    (e : (cut G v).edge a b) : (P.snap σ a).across (P.snap σ b) :=
  let t := P.part_link (fun _ : Unit => σ) e
  ⟨t.1,t.2.1⟩

theorem Panel.snap_bc (P : Panel G v x l f c) (σ : Bits G v x l c) (h : (P.frame a).bc) :
    (P.snap σ a).bc := by
  have t := P.snap_sub σ a
  have g := P.frame_good a
  simp only [Frame.subset,Frame.good,Frame.ad,Frame.bc] at *
  grind only

theorem Panel.snap_trip (P : Panel G v x l f c) (σ : Bits G v x l c)
    (na : ¬ (P.frame a).root) (nb : ¬ (P.frame b).root) (nd : ¬ (P.frame d).root)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    Frame.Trip (P.snap σ a) (P.snap σ b) (P.snap σ d) :=
  ⟨P.snap_solo σ na,P.snap_solo σ nb,P.snap_solo σ nd,
    P.snap_across σ ab,P.snap_across σ bd,P.snap_across σ da⟩

theorem Panel.snap_leg (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    {η : Bits G v x l c'} (h : P.half σ = Q.start η)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    ViewPair.leg ⟨P.snap σ a,Q.snap η a⟩ ⟨P.snap σ b,Q.snap η b⟩
      ⟨P.snap σ d,Q.snap η d⟩ := by
  have e : P.batch Q (fun _ : Unit => σ) (fun _ => η) := fun _ => h
  exact ⟨P.batch_disjoint (Q := Q) bad e (P.finite.2 _ _ ab).1,
    P.batch_exclude (Q := Q) bad e ab,P.batch_exclude (Q := Q) bad e ((cut G v).symm ab),
    P.batch_witness (Q := Q) bad e ab bd da⟩

theorem Panel.snap_traverse (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    {η : Bits G v x l c'} (h : P.half σ = Q.start η)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    ViewPair.traverse ⟨P.snap σ a,Q.snap η a⟩ ⟨P.snap σ b,Q.snap η b⟩
      ⟨P.snap σ d,Q.snap η d⟩ :=
  ⟨P.snap_leg (Q := Q) bad h ab bd da,P.snap_leg (Q := Q) bad h bd da ab,
    P.snap_leg (Q := Q) bad h da ab bd⟩

end Xinghan.Joint
