import ThirteenStarTicks

/-! 在同一组全部实现中选择固定的外邻点。存在量词在行参数之前。 -/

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


variable (t : StarRun P Q R j p₀ q₀)


theorem StarRun.force_a (a₀ : (t.front a).now.la) (ad : (P.frame a).ad)
    (σ : Bits G v x l c) : P.start σ a = f A := by
  change (P.part t.ι a).la at a₀
  rw [P.row_off t.h (fun h => (P.frame_good _).mp ad (t.out _ h).1)] at a₀
  exact (P.ad_two (P.frame_ad.mp ad) σ).resolve_right fun k => a₀.2.1 ⟨σ,k⟩

theorem StarRun.force_d (d₀ : (t.front a).now.ld) (ad : (P.frame a).ad)
    (σ : Bits G v x l c) : P.start σ a = f D := by
  change (P.part t.ι a).ld at d₀
  rw [P.row_off t.h (fun h => (P.frame_good _).mp ad (t.out _ h).1)] at d₀
  exact (P.ad_two (P.frame_ad.mp ad) σ).resolve_left fun k => d₀.2.1 ⟨σ,k⟩

def Panel.constant_neighbor (P : Panel G v x l f c) (u a : V) (k : Ink) :=
  (cut G v).edge a u ∧ ∀ σ, P.start σ a = f k

def Panel.band (P : Panel G v x l f c) (j : K G v x l c) (p₀ : Bool) (u : V) :=
  ∃ a b d e, P.constant_neighbor u a A ∧ P.constant_neighbor u b A ∧
    P.constant_neighbor u d D ∧ P.constant_neighbor u e D ∧
    ∀ σ, σ j = p₀ →
      P.history σ a 1 = A ∧ P.history σ b 1 = D ∧
      P.history σ d 7 = A ∧ P.history σ e 7 = B

theorem StarRun.band (surf : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (len : (P.star j fs).length = 12) (k : t.complete_arm fs u z) :
    P.band j p₀ u := by
  obtain ⟨a,aa,ma⟩ := (t.arm_places surf len k 2 (by decide)).1
  obtain ⟨b,bb,mb⟩ := (t.arm_places surf len k 4 (by decide)).1
  obtain ⟨d,dd,md⟩ := (t.arm_places surf len k 0 (by decide)).2
  obtain ⟨e,ee,me⟩ := (t.arm_places surf len k 4 (by decide)).2
  have sb : t.slope u b = 4 := by
    have o := t.from_a k.1 mb.1 bb
    have r := mb.2.2
    omega
  have se : t.slope u e = -2 := by
    have o := t.from_d k.1 me.1 ee
    have r := me.2.2
    omega
  obtain ⟨_,fb⟩ := edge_seen surf links k.1.2.1 ((cut G v).symm mb.1) k.1.1.1
  obtain ⟨_,fe⟩ := edge_seen surf links k.1.2.1 ((cut G v).symm me.1) k.1.1.1
  obtain ⟨_,he⟩ := P.across surf k.1.1.1 fe
  refine ⟨a,b,d,e,⟨ma.1,t.force_a aa ma.2.1⟩,⟨mb.1,t.force_a bb mb.2.1⟩,
    ⟨md.1,t.force_d dd md.2.1⟩,⟨me.1,t.force_d ee me.2.1⟩,?_⟩
  intro σ h
  obtain ⟨η,rfl⟩ := (t.h σ).mp h
  exact ⟨t.before_c k.1 aa ma η,t.earlier surf len k.1 fb mb.2.1 bb sb η,
    t.after_b k.1 dd md η,t.later surf len k.1 he me.2.1 ee se η⟩

end Xinghan.Joint
