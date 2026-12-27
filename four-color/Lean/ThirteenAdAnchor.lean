import ThirteenAdTotal

/-! 非零配对的另一侧必为真正的固定 AD 顶点。 -/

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


theorem Frame.empty_ad {k : Frame} (good : k.good) (m : k.a ∧ k.d) :
    ¬k.la ∧ ¬k.lb ∧ ¬k.lc ∧ ¬k.ld ∧ ¬k.ra ∧ ¬k.rd := by
  simp only [Frame.good,la,lb,lc,ld,ra,rd,ad,bc] at *
  grind only

theorem ViewPair.blank {k : ViewPair} (good : k.now.good) (m : k.now.a ∧ k.now.d)
    (h : ViewPair) : k.index h = 0 := by
  obtain ⟨p,q,r,s,t,v⟩ := Frame.empty_ad good m
  simp [index,unitOf,cross,swap,leftBank,rightBank,east,west,north,south,p,q,r,s,t,v]

variable (run : AdRun P Q j p₀ q₀)


theorem AdRun.blank (hd : ¬ P.onBit j d) (ad : (P.frame d).a ∧ (P.frame d).d)
    (a : V) (θ : Bool) : run.edge θ d a = 0 := by
  unfold edge
  rw [run.view_both hd]
  exact ViewPair.blank (P.frame_good d) ad _

theorem AdRun.free_zero
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a)
    (m : P.loosePair a b) (hd : ¬P.onBit j d) (ad : (P.frame d).a ∧ (P.frame d).d) :
    run.jump a b = 0 := by
  have p := run.flat (θ := true) (.inr (.inl (.inl m.1.1))) (.inr (.inl (.inl m.2.1)))
    (.inr (.inr ad)) ab bd da
  have q := run.flat (θ := false) (P.loose_off run.relation m.1) (P.loose_off run.relation m.2)
    hd ab bd da
  rw [run.skew true b d,run.blank hd ad,run.blank hd ad] at p
  rw [run.skew false b d,run.blank hd ad,run.blank hd ad] at q
  rw [run.jump_on_bc ab (.inl m.1.1) (.inl m.2.1)]
  omega

theorem AdRun.anchor
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a)
    (m : P.loosePair a b) (hd : ¬P.onBit j d) (ne : run.jump a b ≠ 0) :
    (P.frame d).anchoredAD := by
  have mix := (P.frame_mixed ab bd da).1
  have ad := (mix.resolve_left (Frame.mobile_not_ad m.1 (P.frame_good a))).resolve_left
    (Frame.mobile_not_ad m.2 (P.frame_good b))
  exact ⟨ad,fun free => ne (run.free_zero ab bd da m hd free)⟩

theorem Panel.anchor_off (P : Panel G v x l f c) (h : (P.frame d).anchoredAD) :
    ¬P.onBit j d := by
  intro on
  have m := P.frame_free.mp (show tag _ _ _ _ ≠ none from
    fun no => by unfold Panel.onBit at on; rw [on] at no; contradiction)
  exact m.elim h.2 (fun bc => (P.frame_good d).mp h.1 (.inl bc.1))

theorem Panel.anchor_link (P : Panel G v x l f c) (h : (P.frame d).anchoredAD)
    (e : (cut G v).edge a d) (m : (P.frame a).mobileBC) :
    P.rSide a ↔ P.rSide d :=
  (P.frame_link e).2.2 (.inr m) (.inl h.1)

end Xinghan.Joint
