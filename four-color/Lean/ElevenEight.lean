import ElevenCost
import ElevenRoadFork

/-!
# 八项表的净量只能来自外项

混合表也适用两个固定割点的结论。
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
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.Ten (stamp Time Clock Avoid)
variable {u z w y g h : V}

open Xinghan.Kempe (Link Two)
open Xinghan.Shadow.Seat

theorem Setup.actual_gate (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (g : P.gateAt fs i a b) : P.collar i a b :=
  g.elim (P.mem_collar surface) (fun h => P.collar_symm (P.mem_collar surface h))

theorem Setup.mixed_gap (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (nz : P.innerSum fs σ i true ≠ 0) :
    8 * (P.innerSum fs σ i true).natAbs + 2 ≤ (fs.flatMap (P.collarAt i)).length := by
  have no : ¬ P.synced fs σ i := fun h => nz (P.uniform_inner hs surface go (.inl h))
  obtain ⟨a,nt⟩ := not_forall.mp no
  obtain ⟨b,h⟩ := not_forall.mp nt
  obtain ⟨m,k⟩ := Classical.not_imp.mp h
  have off := mt (P.align_iff hs (P.mem_collar surface m)).mpr k
  let W (u : V) := ¬ P.alignedAt σ u
  have lo := P.flagCount_one W hs surface (.inl m) k
  have ge : 2 ≤ lineSum (fun a _ => unitOf (W a)) (fs.flatMap (P.collarAt i)) := by
    apply byContradiction
    intro n
    have eq := lo.2 (by omega) _ _ (.inr m) off
    have edge := (P.mem_collar surface m).2.2.1
    exact (valid (pin := lanePin x l) P.proper σ).1 a b edge (congrArg _ eq.symm)
  have count (L : List (Ten.Edge V)) :
      lineSum (fun a _ => unitOf (W a)) L +
      lineSum (fun a _ => unitOf (P.alignedAt σ a)) L = (L.length : Int) := by
    induction L with
    | nil => rfl
    | cons e L ih =>
      rw [line_cons,line_cons,List.length_cons]
      by_cases on' : P.alignedAt σ e.1 <;>
        simp only [W,unitOf,on',not_true_eq_false,not_false_eq_true,ite_true,ite_false] at ih ⊢ <;> omega
  have eq := count (fs.flatMap (P.collarAt i))
  have bound := P.eight_inner hs surface go
  unfold Setup.sameCount at bound
  omega

theorem Setup.only_outer_eight (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (small : (fs.flatMap (P.collarAt i)).length ≤ 8) :
    P.innerSum fs σ i true = 0 ∧ P.net fs σ i = 10 * P.outerSum fs σ i := by
  have h : P.innerSum fs σ i true = 0 := by
    apply byContradiction
    intro nz
    have := P.mixed_gap hs surface go nz
    omega
  exact ⟨h,by rw [P.integer_balance hs surface go true,h,Int.add_zero]⟩

theorem Setup.all_eight_pair (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8) :
    P.oldCount fs σ i = 2 ∧ P.dualCount fs σ i = 1 ∧
    ∃ b d z t, P.gateAt fs i b d ∧ P.moveEvent σ d b ∧ P.lostGate σ i b ∧
      P.gateAt fs i z t ∧ P.sharedPrefix σ i z ∧ z ≠ b ∧
      ∀ u w, P.gateAt fs i u w →
        (runHit G v x f (P.start σ) 0 u ↔ u = b ∨ u = z) := by
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have out : P.outerSum fs σ i ≠ 0 := by
    have := (P.only_outer_eight hs surface go small).2
    omega
  obtain ⟨b,d,z,t,bd,event,⟨old,lost⟩,zt,ne,path,_⟩ := P.outer_bypass hs ht surface links go out
  have common := P.prefix_hits path
  have mark := P.dualCount_one hs surface zt common
  have fixed := P.flagCount_one (P.lostGate σ i) hs surface bd ⟨old,lost⟩
  rw [P.lostGate_count] at fixed
  have bound := P.mixed_four hs surface go
  have two : P.oldCount fs σ i = 2 := by omega
  have one : P.dualCount fs σ i = 1 := by omega
  have dual := mark.2 one
  refine ⟨two,one,b,d,z,t,bd,event,⟨old,lost⟩,zt,path,ne,fun u w g => ⟨fun h => ?_,?_⟩⟩
  · by_cases k : runHit G v x f (P.start (toggleAt i σ)) 0 u
    · exact .inr (dual _ _ g ⟨h,k⟩)
    · exact .inl (fixed.2 (by omega) _ _ g ⟨h,k⟩)
  · rintro (rfl|rfl)
    · exact old
    · exact common.1

theorem Setup.all_eight_pinch (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8) :
    ∃ b d z w y u, P.Narrow fs σ i b d z w y u := by
  obtain ⟨_,_,b,d,z,t,bd,ev,lost,zt,path,ne,hits⟩ := P.all_eight_pair hs ht surface links nz small
  have common := P.prefix_hits path
  have e := P.actual_gate surface bd
  obtain ⟨a,m,_⟩ := e.2.2.2
  have mi := P.bc_iff.mpr ⟨a,m⟩
  obtain ⟨left,right⟩ := P.event_roots hs ht e ev
  have pair := P.two_hops hs ht surface links e left right (by
    intro u t g h k
    exact ((hits _ _ g).mp h).resolve_right (fun eq => P.ac_disjoint ht (eq.symm ▸
      (show Link (cut G v).edge (P.start (toggleAt i σ)) (f A) (f C) (x p) z from common.2)) k))
  obtain ⟨y,a',t',my,cy,by',ya,ab,gate,hit⟩ :=
    pair σ p left (fun _ off => ⟨rfl,(P.outer_common_color mi σ off).symm⟩)
  have eq := ((hits _ _ gate).mp hit).resolve_left ab
  subst a'
  obtain ⟨u,w,h,mu,cu,bu,uw,wb,wh,ws⟩ :=
    pair _ s right (fun _ off => ⟨P.outer_common_color mi σ off,rfl⟩)
  have wz : w ≠ z := by
    rintro rfl
    exact P.ac_disjoint ht common.2 ws
  have we := P.actual_gate surface wh
  have ac := ws.ends
  unfold Two at ac
  rw [← P.outer_common_color mi σ (fun n => we.1 (P.owner_tag n).1)] at ac
  have old := P.dual_root hs (P.finite.2 _ _ we.2.2.1).1 ac
    (fun k => ((hits _ _ wh).mp k).elim wb wz)
  have inside {a} (m : P.owner a = some i) : P.start σ a ≠ P.start (toggleAt i σ) a :=
    (P.single_source (fun _ off => (ReturnOrder.set_off _ _ off).symm)
      (by simp [ReturnOrder.set_at]) a).mpr ((tag_mem_iff i a).mp (P.owner_tag m).2)
  have next := (P.start_inside my (toggleAt i σ)).resolve_right (fun k => inside my (cy.trans k.symm))
  have prev := (P.start_inside mu σ).resolve_right (fun k => inside mu (k.trans cu.symm))
  have yn : y ≠ u := by
    rintro rfl
    exact nomatch P.chart.separate (prev.symm.trans cy)
  exact ⟨b,d,z,w,y,u,bd,ev,lost,⟨t,zt⟩,path,⟨h,wh⟩,old,ws,⟨ne,wb,wz⟩,hits,⟨my,mu,yn⟩,
    ⟨(cut G v).symm ya,(cut G v).symm by',bu,uw⟩,⟨cy,next,prev,cu⟩,
    P.pinch common.2 right ((cut G v).symm ya) ((cut G v).symm by'),P.pinch left old bu uw⟩


end Xinghan.Joint
