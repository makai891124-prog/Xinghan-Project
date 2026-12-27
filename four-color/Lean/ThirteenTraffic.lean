import ThirteenDeparture

/-! 两个方向都严格多于双方各自的一半，会产生零环量与边界二的矛盾。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube Stuck5 runRole runHit paletteAt)
open Xinghan.Twin (K)
open Xinghan.Ten (border Time Follows)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {M N S : List (V → Color)} {p₁ p₂ : V → Color}

variable {X Y : V → Frame}

def readPair (X Y : V → Frame) (a : V) : ViewPair := ⟨X a,Y a⟩

theorem Panel.first_leg (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (g : P.takeoff Q X) (h : P.land Q Y)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    (readPair X Y a).leg (readPair X Y b) (readPair X Y d) := by
  have rel (ξ : P.departure Q) (t : V) := (P.five_arc Q ξ t).1.relations
  have across {u z} (e : (cut G v).edge u z) :
      Frame.exclude (X u) (Y u) (X z) (Y z) := by
    obtain ⟨mu,mz⟩ := P.finite.2 _ _ e
    obtain ⟨x₁,x₂,_⟩ := P.dep_early Q g u
    obtain ⟨y₁,y₂,_⟩ := P.dep_early Q g z
    obtain ⟨u₁,u₂,_⟩ := P.dep_late Q h mu
    obtain ⟨v₁,v₂,_⟩ := P.dep_late Q h mz
    rw [Frame.exclude,x₁,x₂,y₁,y₂,u₁,u₂,v₁,v₂]
    constructor
    · apply transfer_exclusion (S := P.departure Q)
      exact fun ξ x y p q => P.five_ne Q ξ e 1 (by decide)
        (((rel ξ u).2.2.1 x y).trans ((rel ξ z).2.2.1 p q).symm)
    have no (ξ : P.departure Q) (x : ¬earlySide (P.arcAt ξ.val u 0))
        (y : ¬lateSide (P.arcAt ξ.val u 4)) (p : ¬earlySide (P.arcAt ξ.val z 0))
        (q : ¬lateSide (P.arcAt ξ.val z 4)) : False :=
      P.five_ne Q ξ e 3 (by decide) (((rel ξ u).2.2.2 x y).trans ((rel ξ z).2.2.2 p q).symm)
    simpa only [not_not] using transfer_exclusion no
  obtain ⟨ma,mb⟩ := P.finite.2 _ _ ab
  have md := (P.finite.2 _ _ bd).2
  refine ⟨?_,across ab,across ((cut G v).symm ab),?_⟩
  · change Frame.disjoint (X a) (Y a)
    obtain ⟨_,_,x₁,x₂⟩ := P.dep_early Q g a
    obtain ⟨_,_,u₁,u₂⟩ := P.dep_late Q h ma
    rw [Frame.disjoint,x₁,x₂,u₁,u₂]
    have no (ξ : P.departure Q) (e : P.arcAt ξ.val a 0 = D)
        (k : P.arcAt ξ.val a 4 = C) : False :=
      nomatch ((rel ξ a).1.mpr e).symm.trans ((rel ξ a).2.1.mp k)
    exact ⟨fun ⟨ξ,x⟩ => ⟨ξ,no ξ x⟩,fun ⟨ξ,y⟩ => ⟨ξ,fun x => no ξ x y⟩⟩
  intro a₁ a₂ b₁ b₂
  have missing {u : V} (mu : u ∈ l) (k : ¬ (X u).d) (z : ¬ (Y u).prevC)
      (ξ : P.departure Q) : ¬ (P.arcAt ξ.val u 2 = C ∨ P.arcAt ξ.val u 2 = D) :=
    fun e => e.elim
      (fun r => k ((P.dep_zero Q g _ D).mpr ⟨ξ,(rel ξ u).1.mp r⟩))
      (fun r => z ((P.dep_four Q h mu).2.1.mpr ⟨ξ,(rel ξ u).2.1.mpr r⟩))
  have either (ξ : P.departure Q) : P.arcAt ξ.val d 0 = D ∨ P.arcAt ξ.val d 4 = C :=
    (triangle_middle (P.five_ne Q ξ ab 2 (by decide)) (P.five_ne Q ξ bd 2 (by decide))
      (P.five_ne Q ξ da 2 (by decide)) (missing ma a₁ a₂ ξ) (missing mb b₁ b₂ ξ)).imp
        (rel ξ d).1.mp (rel ξ d).2.1.mpr
  obtain ⟨_,_,t,k⟩ := P.dep_early Q g d
  obtain ⟨_,_,r,m⟩ := P.dep_late Q h md
  constructor
  · intro e
    obtain ⟨ξ,ne⟩ := k.mp e
    exact r.mpr ⟨ξ,(either ξ).resolve_left ne⟩
  intro e
  obtain ⟨ξ,ne⟩ := m.mp e
  exact t.mpr ⟨ξ,(either ξ).resolve_right ne⟩

theorem Panel.first_trip (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (g : P.takeoff Q X) (h : P.land Q Y)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    (readPair X Y a).traverse (readPair X Y b) (readPair X Y d) :=
  ⟨P.first_leg Q g h ab bd da,P.first_leg Q g h bd da ab,P.first_leg Q g h da ab bd⟩

theorem Panel.no_two_tilts (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x) (g : P.tilt Q) : ¬ Q.tilt P := by
  intro h
  obtain ⟨σ,p⟩ := P.join_live Q (by have := g.2; have := h.1; omega)
  obtain ⟨η,q⟩ := Q.join_live P (by have := g.1; have := h.2; omega)
  obtain ⟨g₁,g₂⟩ := P.tilt_reads Q g
  obtain ⟨h₁,h₂⟩ := Q.tilt_reads P h
  have total := rim (P.sector Q) (fun _ _ => ViewPair.reverse_index _ _) (by
    intro a b d ab bd da
    obtain ⟨m,n⟩ := P.slice_route Q id ab bd da
    have good (u : V) : (P.see Q u).now.good ∧ (P.see Q u).mid.good :=
      ⟨P.frame_good u,Q.frame_good u⟩
    exact ViewPair.flat_index (ViewPair.of_traverse (good a) (good b) (good d) m n
      (P.first_trip Q (P.full_takeoff Q g₁) (P.full_land Q ⟨η,q.1⟩ g₂) ab bd da)
      (Q.first_trip P (Q.full_takeoff P h₁) (Q.full_land P ⟨σ,p.1⟩ h₂) ab bd da)))
  rw [P.sector_rim Q p q] at total
  omega

theorem Panel.traffic_limit (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x) :
    2 * min (P.traffic Q).length (Q.traffic P).length ≤ max P.space.length Q.space.length := by
  have := P.no_two_tilts Q rim
  unfold tilt at this
  omega

end Xinghan.Joint
