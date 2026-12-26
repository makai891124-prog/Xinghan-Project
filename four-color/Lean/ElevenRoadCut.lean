import ElevenRoad

/-!
# 八条异侧对边下的两个固定割点

找到两段两条边的 AC 路后，只需把中间一个点放回另一份实现。
这个点必在该实现的每一条 BD 路上。两个点先于阻挡路选定。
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


/-- 任一 BD 路必须通过指定点。 -/
def Setup.mustPass (P : Setup G v x l f c) (σ : Bits G v x l c) (u : V) :=
  ∀ R : V → Prop, P.bdThrough σ R → R u

theorem Setup.pinch (P : Setup G v x l f c) (left :
    Link (cut G v).edge (P.start σ) (f A) (f C) (x p) a)
    (right : Link (cut G v).edge (P.start σ) (f A) (f C) (x s) b)
    (au : (cut G v).edge a u) (ub : (cut G v).edge u b) : P.mustPass σ u := by
  let w := fun k => Two (P.start σ) (f A) (f C) k ∨ k = u
  have m : Walk (cut G v).edge w (x p) a :=
    Fixed.stay_inside left (fun _ h => .inl h.ends)
  have n := (m.step (.inl au) (.inr rfl)).step (.inl ub) (.inl right.ends)
  intro R road
  obtain ⟨v',h,r,d⟩ := P.cross_meet n right road
  rcases h with (ac|rfl)|ac
  · exact (P.cross_distinct ac d rfl).elim
  · exact r
  · exact (P.cross_distinct ac d rfl).elim

theorem Setup.outer_common_color (P : Setup G v x l f c)
    (mi : i ∈ P.bc) (σ : Bits G v x l c) (out : P.owner u ≠ some i) :
    P.start σ u = P.start (toggleAt i σ) u := by
  apply byContradiction
  intro ne
  have m : i.val u := (P.single_source (i := i) (σ := σ) (τ := toggleAt i σ)
    (fun _ h => (ReturnOrder.set_off _ _ h).symm)
    (by simp [toggleAt,ReturnOrder.set_at]) u).mp ne
  exact out (by simp [Setup.owner,P.bc_member mi m,tag_of_mem i m])

/-- b 丢失，z 共同，w 在两份实现均属 s 一侧，且三者互异。 -/
structure Setup.Narrow (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) (b d z w y u : V) : Prop where
  gate : P.gateAt fs i b d
  event : P.moveEvent σ d b
  lost : P.lostGate σ i b
  other : ∃ a, P.gateAt fs i z a
  prefixPath : P.sharedPrefix σ i z
  third : ∃ a, P.gateAt fs i w a
  missOld : Link (cut G v).edge (P.start σ) (f A) (f C) (x s) w
  missNew : Link (cut G v).edge (P.start (toggleAt i σ)) (f A) (f C) (x s) w
  diff : z ≠ b ∧ w ≠ b ∧ w ≠ z
  hits : ∀ a t, P.gateAt fs i a t → (runHit G v x f (P.start σ) 0 a ↔ a = b ∨ a = z)
  interior : P.owner y = some i ∧ P.owner u = some i ∧ y ≠ u
  steps : (cut G v).edge z y ∧ (cut G v).edge y b ∧
    (cut G v).edge b u ∧ (cut G v).edge u w
  color : P.start σ y = f C ∧ P.start (toggleAt i σ) y = f B ∧
    P.start σ u = f B ∧ P.start (toggleAt i σ) u = f C
  cutNew : P.mustPass (toggleAt i σ) y
  cutOld : P.mustPass σ u

theorem Setup.oct_pinch (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (op : P.opposed fs σ i)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8) :
    ∃ b d z w y u, P.Narrow fs σ i b d z w y u := by
  obtain ⟨_,_,b,d,z,t,bd,ev,lost,zt,path,ne,hits⟩ := P.oct_pair hs ht surface links op nz small
  have common := P.prefix_hits path
  have e := (P.opposed_gate hs surface op bd).1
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
  have we := (P.opposed_gate hs surface op wh).1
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
