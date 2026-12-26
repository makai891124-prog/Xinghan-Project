import CoherentCollar
import ReturnNet
import BitMove
import CoherentCircuit

/-!
# 从固定 AD 对边的净绕量差回溯初始分量

传播经过两份真实轨迹的 Kempe 连通性差。一步可能沿整个双色分量传递，
时刻上界不是图距离上界。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph Supports cut DoubleUse)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two)
open Xinghan.BitFiber
open Xinghan.Fixed (Wheel Good Stuck5 back5 lanePin laneSupport switchCube)
open Xinghan.Twin (K)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {u z : V}

variable {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i : K G v x l c}

open Xinghan.Flux (Surface)
variable {fs : List (Ten.Face V)} {a : Bits G v x l c} {L : List (K G v x l c)}
  {j : K G v x l c} {b d : Bool}

open Xinghan.ReturnFront (Chain run_source back_source)

theorem Setup.bc_member (P : Setup G v x l f c) (mi : i ∈ P.bc) (m : i.val z) :
    mask c z = (f B).1 := by
  obtain ⟨r,hr⟩ := P.bc_iff.mp mi
  have ⟨bit,t⟩ := P.owner_tag hr
  have k := (tag_mem_iff i r).mp t
  obtain ⟨o,_,eq⟩ := i.property
  rw [eq] at m k
  exact (mask_along m).symm.trans ((mask_along k).trans bit)

def Setup.transmits (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (z : V) (t : Ten.Time) (u : V) : Prop :=
  P.history σ u t ≠ P.history τ u t ∧
  if t.val < 5 then Chain G v x f (P.start σ) (P.start τ) z t.val u
  else ∃ y, Chain G v x f (P.start σ) (P.start τ) z 5 y ∧
    Chain G v x f (P.half σ) (P.half τ) y (t.val - 5) u

theorem Setup.trace_time (P : Setup G v x l f c) {t : Ten.Time}
    (diff : P.history σ u t ≠ P.history τ u t) :
    ∃ z, P.start σ z ≠ P.start τ z ∧ P.transmits σ τ z t u := by
  have delta := diff
  unfold Setup.history Ten.tape Ten.weave at delta
  by_cases early : t.val < 5
  · simp only [early, ↓reduceIte,Fixed.runRole] at delta
    have ne : Fixed.run5 G v x f (P.start σ) t.val u ≠
        Fixed.run5 G v x f (P.start τ) t.val u := fun e => delta (by rw [e])
    obtain ⟨z,n,h⟩ := run_source ne
    exact ⟨z,n,diff,by rw [ite_eq_left early]; exact h⟩
  · simp only [early, ↓reduceIte,Fixed.runRole] at delta
    have ne : Fixed.run5 G v x f (P.half σ) (t.val-5) u ≠
        Fixed.run5 G v x f (P.half τ) (t.val-5) u := fun e => delta (by rw [e])
    obtain ⟨y,n,h⟩ := run_source ne
    obtain ⟨z,n',g⟩ := back_source n
    exact ⟨z,n',diff,by rw [ite_eq_right early]; exact ⟨y,g,h⟩⟩

def Setup.signal (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (i j : K G v x l c) : Prop :=
  ∃ z u w, ∃ t : Ten.Time, i.val z ∧ P.collar j u w ∧ z ≠ u ∧ 0 < t.val ∧ P.transmits σ τ z t u

theorem Setup.relay_to_clock (P : Setup G v x l f c)
    (mi : i ∈ P.bc) (off : ∀ k, k ≠ i → σ k = τ k) (ne : σ i ≠ τ i)
    (ad : mask c u ≠ (f B).1) (neq : P.history σ u ≠ P.history τ u) :
    ∃ z, ∃ t : Ten.Time, i.val z ∧ z ≠ u ∧ 0 < t.val ∧ P.transmits σ τ z t u := by
  obtain ⟨t,dt⟩ : ∃ t, P.history σ u t ≠ P.history τ u t := by
    exact byContradiction fun h => neq (funext fun t => byContradiction fun n => h ⟨t,n⟩)
  obtain ⟨z,orig,h⟩ := P.trace_time dt
  have mem := (P.single_source off ne z).mp orig
  have sep : z ≠ u := fun h => ad (h ▸ P.bc_member mi mem)
  refine ⟨z,t,mem,sep,?_,h⟩
  have path := h.2
  apply byContradiction
  intro zero
  have eq : t.val = 0 := by omega
  rw [eq,ite_eq_left (by decide : 0 < 5)] at path
  exact sep path

theorem Setup.net_signal (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (mi : i ∈ P.bc) (off : ∀ k, k ≠ i → σ k = τ k) (ne : σ i ≠ τ i)
    (diff : P.net fs σ j ≠ P.net fs τ j) : P.signal σ τ i j := by
  obtain ⟨u,w,e,neq⟩ := P.net_vertex hs ht surface diff
  obtain ⟨z,t,mem,rest⟩ := P.relay_to_clock mi off ne e.1 neq
  exact ⟨z,u,w,t,mem,e,rest⟩

theorem Setup.line_changed (P : Setup G v x l f c) {r y : V} {es : List (V × V)}
    (path : Travel (P.collar j) r y es)
    (diff : lineSum (P.weight σ) es ≠ lineSum (P.weight τ) es) :
    ∃ u w, (u,w) ∈ es ∧ P.collar j u w ∧ P.weight σ u w ≠ P.weight τ u w := by
  induction path with
  | here => exact (diff rfl).elim
  | @next u w _ _ e _ ih =>
    by_cases eq : P.weight σ u w = P.weight τ u w
    · rw [line_cons,line_cons,eq] at diff
      obtain ⟨z,k,m,tail⟩ := ih (fun h => diff (by rw [h]))
      exact ⟨z,k,List.mem_cons_of_mem _ m,tail⟩
    exact ⟨u,w,List.mem_cons_self,e,eq⟩

/-- 在同一条简单闭走上定位收到初态差异的边，保留路径方向。 -/
def Setup.detects (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (i j : K G v x l c) (es : List (V × V)) : Prop :=
  ∃ u w, (u,w) ∈ es ∧ P.collar j u w ∧ P.weight σ u w ≠ P.weight τ u w ∧
    ∃ y z, ∃ t : Ten.Time, (y = u ∨ y = w) ∧ i.val z ∧ z ≠ y ∧ 0 < t.val ∧
      P.transmits σ τ z t y

theorem Setup.detect_on (P : Setup G v x l f c)
    (mi : i ∈ P.bc) (off : ∀ k, k ≠ i → σ k = τ k) (ne : σ i ≠ τ i)
    {r : V} {es : List (V × V)} (path : Travel (P.collar j) r r es)
    (diff : lineSum (P.weight σ) es ≠ lineSum (P.weight τ) es) : P.detects σ τ i j es := by
  obtain ⟨u,w,m,e,h⟩ := P.line_changed path diff
  refine ⟨u,w,m,e,h,?_⟩
  by_cases eq : P.history σ u = P.history τ u
  · have n : P.history σ w ≠ P.history τ w :=
      fun k => h (by unfold Setup.weight; rw [eq,k])
    obtain ⟨z,t,g⟩ := P.relay_to_clock mi off ne e.2.1 n
    exact ⟨w,z,t,.inr rfl,g⟩
  obtain ⟨z,t,g⟩ := P.relay_to_clock mi off ne e.1 eq
  exact ⟨u,z,t,.inl rfl,g⟩

end Xinghan.Joint
