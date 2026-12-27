import ThirteenExtReach

/-!
# 从 p 端截取一次真正换门的穿越

先剪去不带外邻居的顶点。任何次同门进出都保留在原侧。
第一次换门时，前门在外面，两扇门必须共用一个初色 C 的内点。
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


theorem Setup.p_end (P : Setup G v x l f c) (hs : P.live σ) {j : Seat}
    (old : runHit G v x f (P.start σ) 0 (x j)) : j = p := by
  have a := Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper σ).2.1
  have read : P.start σ (x j) = f (Shadow.raw j) := by
    have h := a.read j
    cases j <;> exact h
  have choice := old.ends.imp (fun h => a.separate (read.symm.trans h))
    (fun h => a.separate (read.symm.trans h))
  cases j with
  | p => rfl
  | q => simp [Shadow.raw] at choice
  | r => exact False.elim <| P.ac_disjoint hs old ((Walk.start (.inr (a.read s))).step
      (.inr (P.wheel.edge r)) (.inl (a.read r)))
  | s => exact False.elim <| P.ac_disjoint hs old (.start (.inr (a.read s)))
  | t => simp [Shadow.raw] at choice

def Setup.portPair (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) (z a : V) :=
  (∃ u d, P.gateAt fs i z u ∧ P.gateAt fs i a d) ∧
  P.along σ i p z ∧ z ≠ a ∧ runHit G v x f (P.start σ) 0 a ∧
  ∃ y, P.owner y = some i ∧ P.start σ y = f C ∧
    (cut G v).edge z y ∧ (cut G v).edge a y

theorem Setup.along_dual (P : Setup G v x l f c)
    (mi : i ∈ P.bc) (path : P.along σ i p z) : P.dualHit σ i z :=
  ⟨P.along_link path (fun _ _ => rfl),P.along_link path
    (fun _ m => (P.outer_common_color mi σ (P.ext_out m)).symm)⟩

theorem Setup.event_hit (P : Setup G v x l f c) (hs : P.live σ)
    (edge : P.collar i b d) (ev : P.moveEvent σ d b) :
    runHit G v x f (P.start σ) 0 b :=
  (P.opening hs edge).1.mpr ⟨(P.collar_pair hs (P.collar_symm edge)).1 0 ev.1,
    fun h => ((P.collar_clock hs edge).sparse 1 h).2 ev.2.2.2⟩

/-- 从外侧的 p 根沿 AC 直接触到一个相邻事件的入口，路径不经过 i。 -/
def Setup.direct (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) :=
  ∃ z w, P.gateAt fs i z w ∧ P.along σ i p z ∧ P.acts σ i z

theorem Setup.first_or_direct (P : Setup G v x l f c)
    (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (nz : P.outerSum fs σ i ≠ 0) :
    P.direct fs σ i ∨ ∃ z a, P.portPair fs σ i z a := by
  obtain ⟨b,d,gate,edge,ev⟩ := P.outer_event surface nz
  have old := P.event_hit hs edge ev
  obtain ⟨a,m,_⟩ := edge.2.2.2
  have mi := P.bc_iff.mpr ⟨a,m⟩
  have ob : P.owner b ≠ some i := fun m => edge.1 (P.owner_tag m).1
  have od : P.owner d ≠ some i := fun m => edge.2.1 (P.owner_tag m).1
  obtain ⟨j,pruned⟩ := P.pruned_ac hs σ (P.finite.2 _ _ edge.2.2.1).1 old.ends
    (i := i) ⟨d,edge.2.2.1,od⟩
  have jp := P.p_end hs (Walk.append old (Fixed.stay_inside pruned (fun _ t => t.ends.1)))
  subst j
  apply or_iff_not_imp_right.mpr
  intro none
  let R := fun u => Two (P.start σ) (f A) (f C) u ∧
    (P.owner u ≠ some i → P.outNeighbor i u)
  have on {u} (m : P.owner u = some i) (ac : Two (P.start σ) (f A) (f C) u) :
      P.start σ u = f C := by
    rcases P.start_inside m σ with k|k
    · rcases ac with h|h <;> exact nomatch P.chart.separate (k.symm.trans h)
    · exact k
  have keep {u} (walk : Walk (cut G v).edge R (x p) u) :
      P.along σ i p u ∨ (P.owner u = some i ∧
        ∃ z w, P.gateAt fs i z w ∧ P.along σ i p z ∧ (cut G v).edge z u) := by
    induction walk with
    | start m => exact .inl (Walk.start ⟨P.p_ext i,m.1⟩)
    | @step u t prev adj ok ih =>
      have e := Reduction.undirect adj
      rcases ih with path|⟨inside,z,w,gate,path,zu⟩
      · have ext := (Walk.ends path).1
        by_cases mt : P.owner t = some i
        · obtain ⟨w,g⟩ := P.contact_gate surface links (P.ext_out ext) (P.ext_next ext) mt e
          exact .inr ⟨mt,u,w,g,path,e⟩
        exact .inl (Walk.step path adj ⟨P.extend_out ext e mt,ok.1⟩)
      · have cu := on inside prev.ends.1
        have out : P.owner t ≠ some i :=
          fun mt => (valid (pin := lanePin x l) P.proper σ).1 u t e (cu.trans (on mt ok.1).symm)
        obtain ⟨r,g⟩ := P.contact_gate surface links out (ok.2 out) inside ((cut G v).symm e)
        have eq : z = t := by
          apply byContradiction
          intro ne
          have h := (P.along_dual mi path).1
          exact none ⟨z,t,⟨w,r,gate,g⟩,path,ne,(h.step (.inl zu) prev.ends.1).step adj ok.1,
            u,inside,cu,zu,(cut G v).symm e⟩
        exact .inl (eq ▸ path)
  have last := (keep (Reduction.reverse_walk pruned)).resolve_right (fun w => ob w.1)
  exact ⟨b,d,gate,last,d,edge,ev⟩

theorem Setup.first_change (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live (toggleAt i σ))
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (nz : P.outerSum fs σ i ≠ 0) :
    ∃ z a, P.portPair fs σ i z a := by
  refine (P.first_or_direct hs surface links nz).resolve_left ?_
  rintro ⟨_,_,_,way,d,edge,ev⟩
  obtain ⟨_,my,_⟩ := edge.2.2.2
  exact P.ac_disjoint ht (P.along_dual (P.bc_iff.mpr ⟨_,my⟩) way).2
    (P.event_roots hs ht edge ev).2

end Xinghan.Joint
