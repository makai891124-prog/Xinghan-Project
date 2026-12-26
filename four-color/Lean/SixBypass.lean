import SixOppositeFlip

/-!
# 失去原入口后，另一条入口须在两份实现中同时可达

共同前缀不经过被翻动的初始分量。每个能由此前缀到达的入口
还要满足其所有邻接对边的中间分组限制。这里没有对边长度假设。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (Time Stamp Edge Face stamp Across AcrossSix AcrossForm circuitSix)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e g h : V}
  {P : Setup G v x l f c} {σ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Face V)}

open Xinghan.BitFiber
open Xinghan.Fixed (runHit lanePin)
open Xinghan.Kempe (Walk Two)
variable {z t : V}

/-- 同一条路径上的每一点都在初始分量外，并在两份起点上同属 AC。 -/
def Setup.sharedPrefix (P : Setup G v x l f c) (σ : Bits G v x l c)
    (i : K G v x l c) (z : V) :=
  Walk (cut G v).edge (fun u => ¬ i.val u ∧ Two (P.start σ) (f A) (f C) u ∧
    Two (P.start (toggleAt i σ)) (f A) (f C) u) (x Seat.p) z

theorem Setup.prefix_hits (P : Setup G v x l f c) (path : P.sharedPrefix σ i z) :
    runHit G v x f (P.start σ) 0 z ∧ runHit G v x f (P.start (toggleAt i σ)) 0 z :=
  ⟨Fixed.stay_inside path (fun _ h => h.ends.2.1),
    Fixed.stay_inside path (fun _ h => h.ends.2.2)⟩

theorem Setup.prefix_gate (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (bd : P.collar i b d) (found : runHit G v x f (P.start σ) 0 b) :
    ∃ z t, P.gateAt fs i z t ∧ P.sharedPrefix σ i z := by
  obtain ⟨y,own,yb,_⟩ := bd.2.2.2
  have mi := P.bc_iff.mpr ⟨y,own⟩
  have rim (j) : P.owner (x j) ≠ some i := by
    have pin : lanePin x l (x j) := .inr ⟨j,rfl⟩
    simp [Setup.owner,tag_pin _ _ pin]
  have both {u} (off : P.owner u ≠ some i) (ac : Two (P.start σ) (f A) (f C) u) :
      ¬ i.val u ∧ Two (P.start σ) (f A) (f C) u ∧
        Two (P.start (toggleAt i σ)) (f A) (f C) u := by
    have no : ¬ i.val u := fun m => off (by simp [Setup.owner,P.bc_member mi m,tag_of_mem i m])
    have same : P.start σ u = P.start (toggleAt i σ) u :=
      byContradiction fun h => no ((P.single_source (i := i)
        (fun k n => (ReturnOrder.set_off _ _ n).symm)
        (by simp [ReturnOrder.set_at]) u).mp h)
    exact ⟨no,ac,by unfold Two; rw [← same]; exact ac⟩
  apply byContradiction
  intro none
  have safe {z} (hit : runHit G v x f (P.start σ) 0 z) :
      P.sharedPrefix σ i z ∧ P.owner z ≠ some i ∧
      ∀ y, (cut G v).edge z y → P.owner y ≠ some i := by
    have next {t r} (ok : P.sharedPrefix σ i t) (out : P.owner t ≠ some i)
        (tr : (cut G v).edge t r) (off : P.owner r ≠ some i) :
        P.sharedPrefix σ i t ∧ P.owner t ≠ some i ∧
        ∀ y, (cut G v).edge t y → P.owner y ≠ some i := by
      refine ⟨ok,out,fun y ty my => ?_⟩
      obtain ⟨u,w,yes,no,face⟩ := links t (fun k => P.owner k = some i) ⟨y,ty,my⟩ ⟨r,tr,off⟩
      have gate : P.gateAt fs i t w :=
        face.imp (fun h => P.link_edge surface h yes out no) (fun h => P.link_edge surface h yes no out)
      exact none ⟨t,w,gate,ok⟩
    induction hit with
    | start ok => exact next (.start (both (rim _) ok)) (rim _) (P.wheel.edge Seat.p) (rim _)
    | step _ adj ok ih =>
      have edge := adj.elim id (cut G v).symm
      have out := ih.2.2 _ edge
      exact next (ih.1.step adj (both out ok)) out ((cut G v).symm edge) ih.2.1
  exact (safe found).2.2 _ ((cut G v).symm yb) own


/-- 所有共同可达的异侧入口，按 3、4 时刻的 D 读数确定另一端。
    若入口在 3 读 D，另一端在 4 读 D。其余情形另一端在 3 读 D。
    若入口在 3、4 都不读 D，另一端还要在 6 读 D。 -/
def Setup.portalRule (P : Setup G v x l f c) (σ : Bits G v x l c) (z t : V) : Prop :=
  ¬ stamp (P.history σ z) 0 ∧ ¬ stamp (P.history σ z) 1 ∧
  stamp (P.history σ t) 0 ∧ mask (P.half σ) t = (f B).1 ∧
  (stamp (P.history σ z) 3 → stamp (P.history σ t) 4) ∧
  (¬ stamp (P.history σ z) 3 → stamp (P.history σ t) 3) ∧
  (¬ stamp (P.history σ z) 3 → ¬ stamp (P.history σ z) 4 → stamp (P.history σ t) 6)

theorem Setup.prefix_rule (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (go : P.out σ i ≠ σ i)
    (path : P.sharedPrefix σ i z) (zt : P.collar i z t) (z₇ : stamp (P.history σ z) 7) :
    P.portalRule σ z t := by
  obtain ⟨first,second⟩ := P.prefix_hits path
  have ⟨z₀,z₁⟩ := (P.opening hs zt).1.mp first
  have tz := P.collar_symm zt
  have t₀ := (Ten.zero_edge (P.collar_pair hs zt) (P.collar_avoid hs zt)
    (P.collar_avoid hs tz)).resolve_left z₀
  have a := P.across_step hs go tz t₀ z₇
  have left (on : stamp (P.history σ z) 3) : stamp (P.history σ t) 4 := by
    have zbc := (P.mid_bit hs zt).mp (.inl on)
    have tbc : mask (P.half σ) t = (f B).1 :=
      byContradiction fun off => P.forbid_flip hs ht zt ((P.opening hs zt).2 first)
        ((P.opening ht zt).2 second) t₀ zbc off
    exact ((P.mid_bit hs tz).mpr tbc).resolve_left (fun k => a.pair.1 3 k on)
  have right (off : ¬ stamp (P.history σ z) 3) : stamp (P.history σ t) 3 := by
    apply byContradiction
    intro miss
    exact z₁ (Ten.first_window a.left a.pair t₀ miss (mt a.gate.1 miss) off)
  refine ⟨z₀,z₁,t₀,(P.mid_bit hs tz).mp ?_,left,right,?_⟩
  · exact (em _).elim (fun h => .inr (left h)) (fun h => .inl (right h))
  · intro off no
    have sparse := a.left 3 (right off)
    exact Ten.last_window a.right a.pair z₇ no sparse.1 sparse.2

theorem Setup.lost_opening (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (bd : P.collar i b d)
    (b₃ : stamp (P.history σ b) 3) (d₆ : stamp (P.history σ d) 6)
    (d₀ : stamp (P.history σ d) 0) :
    runHit G v x f (P.start σ) 0 b ∧ ¬ runHit G v x f (P.start (toggleAt i σ)) 0 b := by
  have db := P.collar_symm bd
  have old := (P.opening hs bd).1.mpr
    ⟨(P.collar_pair hs db).1 0 d₀,fun h => ((P.collar_clock hs bd).sparse 1 h).2 b₃⟩
  refine ⟨old,fun new => P.forbid_flip hs ht bd ((P.opening hs bd).2 old)
    ((P.opening ht bd).2 new) d₀ ((P.mid_bit hs bd).mp (.inl b₃)) ?_⟩
  exact mt (P.mid_bit hs db).mpr (not_or.mpr
    ⟨(P.collar_pair hs bd).1 3 b₃,fun h => ((P.collar_clock hs db).sparse 4 h).2 d₆⟩)

theorem Setup.across_bypass (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (go : P.out σ i ≠ σ i)
    (bd : P.collar i b d) (b₃ : stamp (P.history σ b) 3)
    (d₆ : stamp (P.history σ d) 6) (d₀ : stamp (P.history σ d) 0) :
    ∃ z t, P.gateAt fs i z t ∧ z ≠ b ∧ P.sharedPrefix σ i z ∧
      ∀ r, P.collar i z r → stamp (P.history σ z) 7 → P.portalRule σ z r := by
  obtain ⟨found,lost⟩ := P.lost_opening hs ht bd b₃ d₆ d₀
  obtain ⟨z,t,gate,path⟩ := P.prefix_gate surface links bd found
  refine ⟨z,t,gate,?_,path,fun _ e => P.prefix_rule hs ht go path e⟩
  rintro rfl
  exact lost (P.prefix_hits path).2

end Xinghan.Joint
