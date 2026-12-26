import SharedPatch

/-!
# 三角面上闭合的边权在一个分量的全部对边上也闭合

只保留接触指定初始分量的边权。一个三角面恰有一个顶点在该分量时，
余下两边的权和等于对边权的负数。分量不触及外圈，所以这些余项之和为零。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.BitFiber (tag_pin)
open Xinghan.Fixed (lanePin)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (Edge Face sides border)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {fs : List (Face V)}

theorem Setup.flat_near (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (i : K G v x l c) (W : V → V → Int) (skew : ∀ a b, W a b = - W b a)
    (flat : ∀ a b d, (cut G v).edge a b → (cut G v).edge b d → (cut G v).edge d a →
      (P.owner a = some i ∨ P.owner b = some i ∨ P.owner d = some i) →
      W a b + W b d + W d a = 0) :
    lineSum W (fs.flatMap (P.collarAt i)) = 0 := by
  let belongs := fun a => P.owner a = some i
  let retained := fun a b => if belongs a ∨ belongs b then W a b else 0
  have same {a b} (ab : (cut G v).edge a b) (ha : belongs a) (hb : ¬ belongs b) :
      P.owner b = none := by
    cases e : P.owner b with
    | none => rfl
    | some j => exact (hb (P.owners_along ha ab (P.owner_tag e).1)).elim
  have one (a b d : V) (ab : (cut G v).edge a b) (da : (cut G v).edge d a) :
      lineSum W (P.oppositeAt i a b d) =
        if belongs a ∧ ¬ belongs b ∧ ¬ belongs d then W b d else 0 := by
    have eq : (P.owner a = some i ∧ P.owner b = none ∧ P.owner d = none) ↔
        (belongs a ∧ ¬ belongs b ∧ ¬ belongs d) := by
      constructor
      · rintro ⟨ha,hb,hd⟩
        exact ⟨ha,by simp [belongs,hb],by simp [belongs,hd]⟩
      · rintro ⟨ha,hb,hd⟩
        exact ⟨ha,same ab ha hb,same ((cut G v).symm da) ha hd⟩
    unfold Setup.oppositeAt
    simp only [eq]
    split <;> simp [lineSum]
  have tri (a b d : V) (ab : (cut G v).edge a b) (bd : (cut G v).edge b d)
      (da : (cut G v).edge d a) :
      lineSum W (P.collarAt i (a,b,d)) + lineSum retained (sides (a,b,d)) = 0 := by
    simp only [Setup.collarAt,line_join,one a b d ab da,one b d a bd ab,one d a b da bd]
    by_cases has : belongs a ∨ belongs b ∨ belongs d
    · have h := flat a b d ab bd da has
      by_cases ha : belongs a <;> by_cases hb : belongs b <;> by_cases hd : belongs d <;>
        simp [lineSum,sides,retained,ha,hb,hd] <;> omega
    · obtain ⟨ha,off⟩ := not_or.mp has
      obtain ⟨hb,hd⟩ := not_or.mp off
      simp [lineSum,sides,retained,ha,hb,hd]
  obtain ⟨faces,inside,order⟩ := surface
  have total : lineSum W (fs.flatMap (P.collarAt i)) + lineSum retained (fs.flatMap sides) = 0 := by
    clear order
    induction fs with
    | nil => rfl
    | cons r fs ih =>
      obtain ⟨ab,bd,da⟩ := faces r List.mem_cons_self
      have h := tri r.1 r.2.1 r.2.2 ab bd da
      change lineSum W (P.collarAt i r) + lineSum retained (sides r) = 0 at h
      have k := ih (fun z m => faces z (List.mem_cons_of_mem _ m))
      rw [List.flatMap_cons,List.flatMap_cons,line_join,line_join]
      omega
  have rim (j : Seat) : ¬ belongs (x j) := by
    have pin : lanePin x l (x j) := .inr ⟨j,rfl⟩
    simp [belongs,Setup.owner,tag_pin _ _ pin]
  have zero : lineSum retained (border x) = 0 := by simp [lineSum,border,retained,rim]
  let w := fun e : Edge V => retained e.1 e.2
  have rev : ∀ a b, w (a,b) = -w (b,a) := by
    intro a b
    simp only [w,retained,show (belongs b ∨ belongs a) = (belongs a ∨ belongs b) from
      propext or_comm]
    split
    · exact skew _ _
    · rfl
  have cancel : lineSum retained (inside.map Prod.swap) = -lineSum retained inside :=
    Ten.sum_opposite w rev inside
  have bal : lineSum retained (fs.flatMap sides) =
      lineSum retained (border x ++ inside ++ inside.map Prod.swap) := Ten.perm_sum (order.map w)
  rw [line_join,line_join,zero,cancel] at bal
  omega

theorem Setup.flat_collar (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (i : K G v x l c) (W : V → V → Int) (skew : ∀ a b, W a b = - W b a)
    (flat : ∀ a b d, (cut G v).edge a b → (cut G v).edge b d → (cut G v).edge d a →
      W a b + W b d + W d a = 0) :
    lineSum W (fs.flatMap (P.collarAt i)) = 0 :=
  P.flat_near surface i W skew (fun a b d ab bd da _ => flat a b d ab bd da)

end Xinghan.Joint
