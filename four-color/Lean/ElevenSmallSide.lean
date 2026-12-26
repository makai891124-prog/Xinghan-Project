import ElevenGlobal

/-!
# 八项表的同侧部分只能使用同一对端点

扣去非零外项占用的六条边，同侧部分至多剩两次出发。
已知一端 b，排除 b 后的同侧出发至多一次，因而另一端唯一。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time Stamp Across)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Ten.Face V)} {u z w y : V}

theorem Setup.small_side_mate (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8)
    (g : P.gateAt fs i b d) (h : P.gateAt fs i b z) (on' : P.alignedAt σ b) :
    d = z := by
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have out := (P.only_outer_eight hs surface go small).2
  have cost := P.mixed_six hs ht surface go
  have upper : P.sameCount fs σ i ≤ 2 := by omega
  let K (u : V) := P.alignedAt σ u ∧ u ≠ b
  let M (u : V) := P.alignedAt σ u ∧ u = b
  have apart (L : List (Ten.Edge V)) :
      lineSum (fun u _ => unitOf (K u)) L + lineSum (fun u _ => unitOf (M u)) L =
      lineSum (fun u _ => unitOf (P.alignedAt σ u)) L := by
    induction L with
    | nil => rfl
    | cons e L ih =>
      have step : unitOf (K e.1) + unitOf (M e.1) = unitOf (P.alignedAt σ e.1) := by
        unfold K M unitOf
        grind only
      rw [line_cons,line_cons,line_cons]
      omega
  have mark {a} (gate : P.gateAt fs i b a) : K a := by
    have edge := P.actual_gate surface gate
    refine ⟨(P.align_iff hs edge).mp on',fun e => ?_⟩
    exact (valid (pin := lanePin x l) P.proper σ).1 _ _ edge.2.2.1 (congrArg _ e.symm)
  have first := (P.flagCount_one M hs surface g ⟨on',rfl⟩).1
  have rest := P.flagCount_one K hs surface h.symm (mark h)
  have eq := apart (fs.flatMap (P.collarAt i))
  unfold Setup.sameCount at upper
  exact rest.2 (by omega) _ _ g.symm (mark g)

end Xinghan.Joint
