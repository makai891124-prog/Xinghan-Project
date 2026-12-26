import ElevenGlobal

/-!
# 丢失门还必须邻接一条没有事件的对边

若门的全部关联边都有事件，利用唯一丢失门可知外项的权恰是一份
顶点势差，沿整表的有向和为零。这里允许混合表和重复的边。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two Link Walk)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit Good)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e u y z w : V}
  {P : Setup G v x l f c} {σ τ ρ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Ten.Face V)}


theorem Setup.event_has_blank (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8)
    (g : P.gateAt fs i b d) (ev : P.moveEvent σ d b) :
    ∃ z, P.gateAt fs i b z ∧ ¬ P.moveEvent σ z b := by
  apply byContradiction
  intro no
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  obtain ⟨two,one,_⟩ := P.all_eight_pair hs ht surface links nz small
  have lost {u z} (gate : P.gateAt fs i u z) (e : P.moveEvent σ z u) :
      P.lostGate σ i u :=
    P.lost_opening hs ht (P.actual_gate surface gate) e.2.2.2 e.2.1 e.1
  have single := P.flagCount_one (P.lostGate σ i) hs surface g (lost g ev)
  rw [P.lostGate_count,two,one] at single
  have iff_event {u z} (gate : P.gateAt fs i u z) : P.moveEvent σ z u ↔ u = b := by
    refine ⟨fun e => single.2 (by decide) _ _ gate (lost gate e),?_⟩
    rintro rfl
    exact byContradiction fun miss => no ⟨z,gate,miss⟩
  let ψ := fun u => if P.alignedAt σ u then (0 : Int) else -unitOf (u = b)
  have zero : P.outerSum fs σ i = 0 := by
    rw [← P.collar_gradient hs surface i ψ]
    unfold Setup.outerSum lineSum
    congr 1
    apply List.map_congr_left
    rintro ⟨u,z⟩ m
    have gate : P.gateAt fs i u z := .inl m
    have same := P.align_iff hs (P.mem_collar surface m)
    change P.drift σ u z = ψ z - ψ u
    simp only [Setup.drift,Setup.flow,iff_event gate,iff_event gate.symm,ψ,same]
    split <;> omega
  apply nz
  rw [(P.only_outer_eight hs surface go small).2,zero,Int.mul_zero]

theorem Setup.event_mates (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8)
    (g : P.gateAt fs i b d) (ev : P.moveEvent σ d b) :
    ∃ z, P.gateAt fs i b z ∧ d ≠ z := by
  obtain ⟨z,m,off⟩ := P.event_has_blank hs ht surface links nz small g ev
  exact ⟨z,m,fun e => off (e ▸ ev)⟩

end Xinghan.Joint
