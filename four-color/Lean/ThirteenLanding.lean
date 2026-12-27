import ThirteenFirstArc

/-!
# 哪一端能逐点覆盖

将出发端和到达端分开。到达端的侧别需要保留第四步的真实命中。
-/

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

def Frame.fieldAt (m : Frame) : Ink → Prop
  | A => m.a
  | B => m.b
  | C => m.c
  | D => m.d

theorem Panel.frame_at (P : Panel G v x l f c) (u : V) (k : Ink) :
    (P.frame u).fieldAt k ↔ P.can u k := by cases k <;> rfl

def Panel.representedBy (P : Panel G v x l f c) (M : List (V → Color)) :=
  ∀ u k, P.can u k ↔ ∃ d ∈ M, d u = f k

def Panel.land (P : Panel G v x l f c) (Q : Panel G v x l f c') (Y : V → Frame) :=
  (Q.someFive) ∧ (∀ u, (Y u).root ↔ (Q.frame u).root) ∧
  ∀ u k, (Y u).fieldAt k ↔ ∃ d ∈ P.arrivals Q, d u = f k

theorem Panel.full_land (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (one : Q.someFive) (g : Q.representedBy (P.arrivals Q)) :
    P.land Q Q.frame :=
  ⟨one,fun _ => Iff.rfl,fun u k => (Q.frame_at _ _).trans (g u k)⟩

theorem Panel.tilt_reads (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (g : P.tilt Q) :
    P.representedBy (P.traffic Q) ∧ Q.representedBy (P.arrivals Q) :=
  ⟨P.majority (P.traffic_nd Q) List.filter_sublist.subset g.1,
    Q.majority (P.arrivals_nd Q) (P.arrivals_sub Q)
      (by simpa only [arrivals,List.length_map] using g.2)⟩

noncomputable def Panel.landingCode (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (ξ : P.departure Q) : Bits G v x l c' :=
  extract (cut G v).edge (lanePin x l) c' (P.send ξ.val)

theorem Panel.landing_eq (P : Panel G v x l f c) (Q : Panel G v x l f c') (ξ : P.departure Q) :
    Q.start (P.landingCode Q ξ) = P.send ξ.val := by
  have i := Q.space_spec.mp ((P.traffic_spec Q).mp ξ.property).2.2
  exact recover Q.proper ⟨i.1.1,i.1.2,i.2⟩

theorem Panel.actual_land (P : Panel G v x l f c) (Q : Panel G v x l f c')
    [Nonempty (P.departure Q)] (one : Q.someFive) :
    P.land Q (Q.lastPart (P.landingCode Q)) := by
  refine ⟨one,fun u => Frame.tint_root _ _ (Q.frame_good u) (Q.part_sub _ u),?_⟩
  intro u k
  have eq : (Q.lastPart (P.landingCode Q) u).fieldAt k ↔
      ∃ ξ : P.departure Q, Q.start (P.landingCode Q ξ) u = f k := by cases k <;> rfl
  simp only [eq,P.landing_eq Q]
  constructor
  · rintro ⟨ξ,h⟩
    exact ⟨_,List.mem_map.mpr ⟨_,ξ.property,rfl⟩,h⟩
  rintro ⟨d,m,h⟩
  obtain ⟨_,n,rfl⟩ := List.mem_map.mp m
  exact ⟨⟨_,n⟩,h⟩

def Panel.takeoff (P : Panel G v x l f c) (Q : Panel G v x l f c') (X : V → Frame) :=
  ∀ u k, (X u).fieldAt k ↔ ∃ d ∈ P.traffic Q, d u = f k

theorem Panel.full_takeoff (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (g : P.representedBy (P.traffic Q)) : P.takeoff Q P.frame :=
  fun u k => (P.frame_at u k).trans (g u k)

noncomputable def Panel.startCode (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (ξ : P.departure Q) : Bits G v x l c :=
  extract (cut G v).edge (lanePin x l) c ξ.val

theorem Panel.start_eq (P : Panel G v x l f c) (Q : Panel G v x l f c') (ξ : P.departure Q) :
    P.start (P.startCode Q ξ) = ξ.val := by
  have i := P.space_spec.mp ((P.traffic_spec Q).mp ξ.property).1
  exact recover P.proper ⟨i.1.1,i.1.2,i.2⟩

theorem Panel.actual_takeoff (P : Panel G v x l f c) (Q : Panel G v x l f c') :
    P.takeoff Q (P.part (P.startCode Q)) := by
  intro u k
  have eq : (P.part (P.startCode Q) u).fieldAt k ↔
      ∃ ξ : P.departure Q, P.start (P.startCode Q ξ) u = f k := by cases k <;> rfl
  simp only [eq,P.start_eq Q]
  exact ⟨fun ⟨ξ,h⟩ => ⟨_,ξ.property,h⟩,fun ⟨d,m,h⟩ => ⟨⟨d,m⟩,h⟩⟩

end Xinghan.Joint
