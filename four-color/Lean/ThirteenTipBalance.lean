import ThirteenTips

/-! 沿每张真实三角面结算跨边读数。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface Integrates)
open Xinghan.Ten (stamp Time Edge)
open Xinghan.ReturnOrder (Frozen)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}


open Xinghan.Ten (Face sides border)

theorem Setup.tip_balance (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (i : K G v x l c) (R : V → V → Int)
    (skew : ∀ a b, R a b = -R b a)
    (away : ∀ a b, P.owner a ≠ some i → P.owner b ≠ some i → R a b = 0)
    (two : ∀ u y z, (cut G v).edge u y → (cut G v).edge y z → (cut G v).edge z u →
      P.owner u ≠ some i → P.owner y = some i → P.owner z = some i →
      R u y + R y z - R u z = 0) :
    tipSum (fun y a b => R b y - R a y) (fs.flatMap (P.tips i)) = 0 := by
  let W := fun y a b => R b y - R a y
  let inside := fun a => P.owner a = some i
  have out {a b} (ab : (cut G v).edge a b) (ha : inside a) (hb : ¬ inside b) :
      P.owner b = none := by
    cases e : P.owner b with
    | none => rfl
    | some j => exact (hb (P.owners_along ha ab (P.owner_tag e).1)).elim
  have part (a b d : V) (ab : (cut G v).edge a b) (da : (cut G v).edge d a) :
      tipSum W (P.tipAt i a b d) =
        if inside a ∧ ¬ inside b ∧ ¬ inside d then W a b d else 0 := by
    have eq : (P.owner a = some i ∧ P.owner b = none ∧ P.owner d = none) ↔
        (inside a ∧ ¬ inside b ∧ ¬ inside d) := by
      constructor
      · rintro ⟨ha,hb,hd⟩
        exact ⟨ha,by simp [inside,hb],by simp [inside,hd]⟩
      · rintro ⟨ha,hb,hd⟩
        exact ⟨ha,out ab ha hb,out ((cut G v).symm da) ha hd⟩
    unfold Setup.tipAt Setup.oppositeAt
    simp only [eq]
    split <;> simp [tipSum]
  have face (a b d : V) (m : (a,b,d) ∈ fs) :
      tipSum W (P.tips i (a,b,d)) = lineSum R (sides (a,b,d)) := by
    obtain ⟨ab,bd,da⟩ := surface.1 _ m
    change (cut G v).edge a b at ab
    change (cut G v).edge b d at bd
    change (cut G v).edge d a at da
    simp only [Setup.tips,tip_join,part a b d ab da,part b d a bd ab,part d a b da bd]
    have sab := skew a b
    have sbd := skew b d
    have sda := skew d a
    by_cases ha : inside a <;> by_cases hb : inside b <;> by_cases hd : inside d <;>
      simp [lineSum,sides,ha,hb,hd,W]
    · exact (P.not_three_owners ab bd da ha hb hd).elim
    · have := two d a b da ab bd hd ha hb; omega
    · have := two b d a bd da ab hb hd ha; omega
    · have := away b d hb hd; omega
    · have := two a b d ab bd da ha hb hd; omega
    · have := away d a hd ha; omega
    · have := away a b ha hb; omega
    · rw [away a b ha hb,away b d hb hd,away d a hd ha]
      omega
  have total (T : List (Face V)) (sub : T ⊆ fs) :
      tipSum W (T.flatMap (P.tips i)) = lineSum R (T.flatMap sides) := by
    induction T with
    | nil => simp [lineSum,tipSum]
    | cons t T ih =>
      have h := face t.1 t.2.1 t.2.2 (sub List.mem_cons_self)
      change tipSum W (P.tips i t) = lineSum R (sides t) at h
      have tail := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      rw [List.flatMap_cons,List.flatMap_cons,tip_join,line_join,h,tail]
  have rim (j : Seat) : P.owner (x j) ≠ some i := by
    have pin : lanePin x l (x j) := .inr ⟨j,rfl⟩
    simp [Setup.owner,tag_pin _ _ pin]
  have boundary (j k) := away _ _ (rim j) (rim k)
  have zero : lineSum R (border x) = 0 := by simp [lineSum,border,boundary]
  obtain ⟨inner,order⟩ := surface.2
  let w := fun e : Edge V => R e.1 e.2
  have cancel : lineSum R (inner.map Prod.swap) = -lineSum R inner :=
    Ten.sum_opposite w skew inner
  have bal : lineSum R (fs.flatMap sides) =
      lineSum R (border x ++ inner ++ inner.map Prod.swap) := Ten.perm_sum (order.map w)
  rw [line_join,line_join,zero,cancel] at bal
  exact (total fs (fun _ m => m)).trans (by omega)

end Xinghan.Joint
