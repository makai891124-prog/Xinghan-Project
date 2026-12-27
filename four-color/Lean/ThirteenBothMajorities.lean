import ThirteenRatios

/-!
# 小块两端分别有超过半数的读数

这里允许首次提前退出和流向别处。大块来回两批的共同坐标仍然存在。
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


def Panel.locked_rows (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (u : V) (j : K G v x l c) (b d : Bool) :=
  u ∈ l ∧ tag (cut G v).edge (lanePin x l) c u = some j ∧
  ((P.frame u).ad ∨ ¬P.rSide u) ∧
  (b = d ↔ (P.frame u).ad ∧ P.rSide u) ∧
  (∀ σ, P.start σ ∈ P.traffic Q → σ j = b) ∧
  (∀ σ, P.start σ ∈ Q.arrivals P → σ j = d)

theorem Panel.common_slice (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x) (left : Q.space.length < 2*(P.traffic Q).length)
    (right : Q.space.length < 2*(Q.traffic P).length) :
    ∃ u j b d, P.locked_rows Q u j b d := by
  letI hl := P.departure_nonempty Q (by omega)
  letI hr := Q.departure_nonempty P (by omega)
  have fi := P.full_land Q (Q.some_five P) (Q.majority (P.arrivals_nd Q) (P.arrivals_sub Q)
    (by simpa only [arrivals,List.length_map] using left))
  have ba := Q.full_takeoff P (Q.majority (Q.traffic_nd P) List.filter_sublist.subset right)
  have miss := P.unmatched Q rim (P.startCode Q) (Q.landingCode P)
    (P.actual_takeoff Q) fi ba (Q.actual_land P (P.some_five Q))
  let φ := P.startCode Q ∘ (@Prod.fst (P.departure Q) (Q.departure P))
  let ψ := Q.landingCode P ∘ (@Prod.snd (P.departure Q) (Q.departure P))
  have gap : ¬ P.compatible φ ψ := by
    have i : Function.Surjective (@Prod.fst (P.departure Q) (Q.departure P)) :=
      fun a => ⟨(a,Classical.choice hr),rfl⟩
    have k : Function.Surjective (@Prod.snd (P.departure Q) (Q.departure P)) :=
      fun a => ⟨(Classical.choice hl,a),rfl⟩
    unfold compatible φ ψ
    rw [P.reindex_part _ i,P.reindex_part _ k]
    exact miss
  obtain ⟨u,j,b,d,m,t,ad,r,s,e⟩ := P.lock_of_fail gap
  refine ⟨u,j,b,d,m,t,ad,r,?_,?_⟩
  · intro σ k
    let ξ : P.departure Q := ⟨P.start σ,k⟩
    have eq := (P.at_tag t _ _).mp (congrFun (P.start_eq Q ξ).symm u)
    exact eq.trans (s (ξ,Classical.choice hr))
  intro σ k
  obtain ⟨a,ma,h⟩ := List.mem_map.mp k
  let ξ : Q.departure P := ⟨a,ma⟩
  have eq := (P.at_tag t _ _).mp (congrFun ((Q.landing_eq P ξ).trans h).symm u)
  exact eq.trans (e (Classical.choice hl,ξ))

end Xinghan.Joint
