import SixOppositeRing
import SixSplit

/-!
# 单个入口的首次命中在初始翻转下保持

从根出发，每一步都在分量外时，原有路径能在翻转后继续使用。
若触及原分量的邻点，由邻点连通性这里已经是入口。
因此唯一能命中的入口在翻转后仍被命中。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (Edge Face stamp)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e g h : V}
  {P : Setup G v x l f c} {σ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Face V)}

open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Shadow.Ink
variable {z t u : V}

theorem Setup.six_corner (R : P.ring6 fs i a b d e g h)
    (portal : P.gateAt fs i z t) : z = a ∨ z = b ∨ z = d ∨ z = e ∨ z = g ∨ z = h := by
  rcases portal with m|m <;> rw [R.mem_iff] at m <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m <;>
    rcases m with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> simp_all

theorem Setup.carry_gate (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (mi : i ∈ P.bc) (found : runHit G v x f (P.start σ) 0 b)
    (single : ∀ z t, P.gateAt fs i z t → runHit G v x f (P.start σ) 0 z → z = b) :
    runHit G v x f (P.start (toggleAt i σ)) 0 b := by
  have rim (j) : P.owner (x j) ≠ some i := by
    have pin : lanePin x l (x j) := .inr ⟨j,rfl⟩
    simp [Setup.owner,tag_pin _ _ pin]
  have same {t} (off : P.owner t ≠ some i) : P.start σ t = P.start (toggleAt i σ) t := by
    apply byContradiction
    intro diff
    have mem := (P.single_source (i := i)
      (fun k n => (ReturnOrder.set_off _ _ n).symm)
      (by simp [ReturnOrder.set_at]) t).mp diff
    exact off (by simp [Setup.owner,P.bc_member mi mem,tag_of_mem i mem])
  apply byContradiction
  intro fail
  have safe {z} (hit : runHit G v x f (P.start σ) 0 z) :
      runHit G v x f (P.start (toggleAt i σ)) 0 z ∧ P.owner z ≠ some i ∧
      ∀ y, (cut G v).edge z y → P.owner y ≠ some i := by
    have next {t r} (path : runHit G v x f (P.start σ) 0 t)
        (ok : runHit G v x f (P.start (toggleAt i σ)) 0 t) (out : P.owner t ≠ some i)
        (tr : (cut G v).edge t r) (off : P.owner r ≠ some i) :
        runHit G v x f (P.start (toggleAt i σ)) 0 t ∧ P.owner t ≠ some i ∧
        ∀ y, (cut G v).edge t y → P.owner y ≠ some i := by
      refine ⟨ok,out,fun y ty my => ?_⟩
      obtain ⟨u,w,yes,no,face⟩ := links t (fun k => P.owner k = some i) ⟨y,ty,my⟩ ⟨r,tr,off⟩
      have gate : P.gateAt fs i t w :=
        face.imp (fun h => P.link_edge surface h yes out no) (fun h => P.link_edge surface h yes no out)
      exact fail ((single _ _ gate path) ▸ ok)
    induction hit with
    | start ok =>
      have sup : Kempe.Two (P.start (toggleAt i σ)) (f A) (f C) (x Seat.p) := by
        unfold Kempe.Two
        rw [← same (rim Seat.p)]
        exact ok
      exact next (.start ok) (.start sup) (rim _) (P.wheel.edge Seat.p) (rim _)
    | @step _ dest prev adj ok ih =>
      have edge := adj.elim id (cut G v).symm
      have out := ih.2.2 _ edge
      have sup : Kempe.Two (P.start (toggleAt i σ)) (f A) (f C) dest := by
        unfold Kempe.Two
        rw [← same out]
        exact ok
      exact next (prev.step adj ok) (ih.1.step adj sup) out ((cut G v).symm edge) ih.2.1
  exact fail (safe found).1

theorem Setup.opening (P : Setup G v x l f c) (hs : P.live σ) (edge : P.collar i u z) :
    (runHit G v x f (P.start σ) 0 u ↔ ¬ stamp (P.history σ u) 0 ∧ ¬ stamp (P.history σ u) 1) ∧
    (runHit G v x f (P.start σ) 0 u → P.history σ u 1 = A) := by
  have ok := valid (pin := lanePin x l) P.proper σ
  have step : Roles.Step (P.history σ u 0) (P.history σ u 1)
      (runHit G v x f (P.start σ) 0 u) :=
    Fixed.role5_step P.wheel ok.1 (Twin.chart_of_same P.chart ok.2.1) hs.1 u 0 (by decide)
  have color : P.history σ u 0 = A ∨ P.history σ u 0 = D := by
    have ink : f (P.history σ u 0) = P.start σ u := P.history_ink hs 0 (by decide) u
    exact (P.ad_two edge.1 σ).imp (fun e => P.chart.separate (ink.trans e))
      (fun e => P.chart.separate (ink.trans e))
  unfold stamp
  rcases color with eq|eq <;> by_cases r : runHit G v x f (P.start σ) 0 u <;>
    simp [Roles.Step,eq,r,Shadow.rev] at step ⊢ <;> simp [step]

theorem Setup.opposite_b (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live (toggleAt i σ))
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (R : P.ring6 fs i a b d e g h)
    (p : P.opposite6 σ a b d e g h ∨ P.opposite6 σ d b a h g e) :
    P.history (toggleAt i σ) b 1 = A := by
  obtain ⟨ab,bd,de,eg,gh,ha⟩ := P.ring6_edges surface R
  obtain ⟨y,own,_⟩ := ab.2.2.2
  have mi := P.bc_iff.mpr ⟨y,own⟩
  have marks : stamp (P.history σ a) 0 ∧ (¬ stamp (P.history σ b) 0 ∧
      ¬ stamp (P.history σ b) 1) ∧ stamp (P.history σ d) 0 ∧ stamp (P.history σ e) 1 ∧
      stamp (P.history σ g) 0 ∧ stamp (P.history σ h) 1 := by
    rcases p with ⟨a₀,b₀,d₀,e₀,g₀,h₀⟩|⟨d₀,b₀,a₀,h₀,g₀,e₀⟩ <;>
      simp only [a₀,b₀,d₀,e₀,g₀,h₀] <;> decide
  obtain ⟨ma,mb,md,me,mg,mh⟩ := marks
  apply (P.opening ht bd).2
  apply P.carry_gate surface links mi ((P.opening hs bd).1.mpr mb)
  intro z t gate hit
  rcases P.six_corner R gate with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (((P.opening hs ab).1.mp hit).1 ma).elim
  · rfl
  · exact (((P.opening hs de).1.mp hit).1 md).elim
  · exact (((P.opening hs eg).1.mp hit).2 me).elim
  · exact (((P.opening hs gh).1.mp hit).1 mg).elim
  · exact (((P.opening hs ha).1.mp hit).2 mh).elim

end Xinghan.Joint
