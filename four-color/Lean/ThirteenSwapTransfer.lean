import ThirteenSwapDoors

/-!
# 两条根路各自必须穿过一个改变朝向的 BC 分量

外侧从 p 走到第一扇门。内侧追踪单翻以后从 s 走向事件的路径。
对后一条路径，只在每次走入内部时使用相同的两扇门，无须假定路径简单。
-/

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


theorem Setup.swapped_outside (P : Setup G v x l f c)
    (ht : P.live τ) (h : P.swapped fs σ τ i a b) :
    ∃ u, P.along σ i p u ∧ ¬ Two (P.start τ) (f A) (f C) u := by
  obtain ⟨_,_,_,pσ,_,_,sτ,_⟩ := h
  apply byContradiction
  intro no
  have reach : Link (cut G v).edge (P.start τ) (f A) (f C) (x p) a :=
    Fixed.stay_inside pσ (fun u w => byContradiction fun k =>
      no ⟨u,w,k⟩)
  exact P.ac_disjoint ht reach (P.along_link sτ (fun _ _ => rfl))

theorem Setup.act_inside (P : Setup G v x l f c)
    (hs : P.live σ) (hs' : P.live (toggleAt i σ))
    (h : P.swapped fs σ τ i a b)
    (gate : P.gateAt fs i z u) (act : P.acts σ i z) : ¬ P.ext i z := by
  intro outside
  obtain ⟨d,edge,ev⟩ := act
  obtain ⟨found,lost⟩ := P.event_roots hs hs' edge ev
  have cA := (P.ad_two edge.1 σ).resolve_right (fun h => by
    rcases found.ends with t|t <;> exact nomatch P.chart.separate (h.symm.trans t))
  obtain ⟨y,my,_⟩ := edge.2.2.2
  obtain ⟨_,_,_,pa,sb,_,_,only⟩ := h
  rcases only _ ⟨outside,cA,u,gate⟩ with rfl|rfl
  · exact P.ac_disjoint hs' (P.along_dual (P.bc_iff.mpr ⟨y,my⟩) pa).2 lost
  · exact P.ac_disjoint hs found (P.along_link sb (fun _ _ => rfl))

theorem Setup.inner_route (P : Setup G v x l f c) {ξ η : Bits G v x l c}
    (hs' : P.live ξ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ ξ)
    (pa : runHit G v x f (P.start ξ) 0 a) (pb : runHit G v x f (P.start η) 0 b)
    (only : ∀ u, P.door fs σ i u → u = a ∨ u = b)
    (agree : ∀ t, ¬ P.ext i t → Link (cut G v).edge (P.start ξ) (f A) (f C) (x s) t →
      Two (P.start η) (f A) (f C) t)
    (path : Link (cut G v).edge (P.start ξ) (f A) (f C) (x s) z)
    (inside : ¬ P.ext i z) : runHit G v x f (P.start η) 0 z := by
  induction path with
  | start => exact (inside (P.s_ext i)).elim
  | @step u z prev adj ok ih =>
    have tz := agree _ inside (prev.step adj ok)
    by_cases eu : P.ext i u
    · have door := P.door_step surface links same same' eu inside
        (Reduction.undirect adj) prev.ends
      rcases only u door with rfl|rfl
      · exact (P.ac_disjoint hs' pa prev).elim
      · exact pb.step adj tz
    exact (ih eu).step adj tz

theorem Setup.swap_transfer (P : Setup G v x l f c)
    (hs' : P.live (toggleAt i σ))
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (mi : i ∈ P.bc)
    (h : P.swapped fs σ τ i a b)
    (agree : ∀ t, ¬ P.ext i t → Link (cut G v).edge (P.start (toggleAt i σ)) (f A) (f C) (x s) t →
      Two (P.start τ) (f A) (f C) t)
    (path : Link (cut G v).edge (P.start (toggleAt i σ)) (f A) (f C) (x s) z)
    (inside : ¬ P.ext i z) : runHit G v x f (P.start τ) 0 z := by
  obtain ⟨_,_,_,pa,_,pb,_,only⟩ := h
  have fixed : Frozen P.bc σ (toggleAt i σ) :=
    fun _ n => ReturnOrder.set_off _ _ (fun e => n (e.symm ▸ mi))
  exact P.inner_route hs' surface links (fun _ _ => rfl) fixed (P.along_dual mi pa).2
    (P.along_link pb (fun _ _ => rfl)) only agree path inside

theorem Setup.swapped_inside (P : Setup G v x l f c)
    (hs : P.live σ) (hs' : P.live (toggleAt i σ)) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (h : P.swapped fs σ τ i a b) (nz : P.outerSum fs σ i ≠ 0) :
    ∃ u, ¬ P.ext i u ∧ Link (cut G v).edge (P.start (toggleAt i σ)) (f A) (f C) (x s) u ∧
      ¬ Two (P.start τ) (f A) (f C) u := by
  obtain ⟨z,d,g,edge,ev⟩ := P.outer_event surface nz
  have act : P.acts σ i z := ⟨d,edge,ev⟩
  obtain ⟨y,my,_⟩ := edge.2.2.2
  have inside := P.act_inside hs hs' h g act
  apply byContradiction
  intro no
  exact P.action_opposite hs ht same same' diff act (P.swap_transfer hs' surface links
    (P.bc_iff.mpr ⟨y,my⟩) h (fun a m ac => byContradiction fun n => no ⟨a,m,ac,n⟩)
    (P.event_roots hs hs' edge ev).2 inside)

end Xinghan.Joint
