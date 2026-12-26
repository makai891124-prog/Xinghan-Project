import ElevenTightFace
import ElevenEight
import ElevenRoadLate

/-!
# 八项表的唯一第零级点

沿净量选取方向，第零级的每条出边都到第一级。入、出边际一致，
第一级仅有一次，故第零级也仅有一次。第零级由第零时刻和第五时刻的
分组决定，翻动本位不会改变这个顶点的读数。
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

theorem Setup.oct_center_count (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (op : P.opposed fs σ i)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8) :
    P.levelCount fs σ i 0 = 1 := by
  obtain ⟨n,t,c,_⟩ := P.oct_single hs ht surface links op nz small
  have tight : 6 * (P.net fs σ i / 10).natAbs + 2 * P.dualCount fs σ i =
      ((fs.flatMap (P.collarAt i)).length : Int) := by omega
  let z u := unitOf (P.heightSix σ i u = 0)
  let o u := unitOf (P.heightSix σ i u = 1)
  let ψ u := if 0 < P.net fs σ i then o u else -z u
  have point (a b) (m : (a,b) ∈ fs.flatMap (P.collarAt i)) :
      z a ≤ o a + (ψ b - ψ a) := by
    have e := P.mem_collar surface m
    rcases P.six_saturation hs ht surface op nz tight m with ⟨pos,h⟩|⟨neg,h⟩
    · have k := fun g => P.next_zero hs e g h
      simp only [ψ,pos,ite_true,z,o,unitOf]
      grind only
    · have back : P.jumpSix σ i b a + P.gateLoad σ i b a = 1 := by
        unfold Setup.jumpSix Setup.flow Setup.gateLoad at h ⊢
        omega
      have k := fun g => P.next_zero hs (P.collar_symm e) g back
      simp only [ψ,show ¬0 < P.net fs σ i by omega,ite_false,z,o,unitOf]
      grind only
  have total (L : List (Ten.Edge V)) (sub : L ⊆ fs.flatMap (P.collarAt i)) :
      lineSum (fun a _ => z a) L ≤ lineSum (fun a _ => o a) L +
        lineSum (fun a b => ψ b - ψ a) L := by
    induction L with
    | nil => exact Int.le_refl _
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      have h := point a b (sub List.mem_cons_self)
      have tail := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      rw [line_cons,line_cons,line_cons]
      omega
  have up := total _ (fun _ m => m)
  rw [P.collar_gradient hs surface i ψ,Int.add_zero] at up
  change P.levelCount fs σ i 0 ≤ P.levelCount fs σ i 1 at up
  have one := (P.two_missed hs ht surface links op nz small).1
  have lo := P.level_lower hs ht surface op nz 0 (by decide) (by decide)
  omega

theorem Setup.center_iff (P : Setup G v x l f c) (hs : P.live σ) (edge : P.collar i a b) :
    P.heightSix σ i a = 0 ↔
      stamp (P.history σ a) 0 ∧ mask (P.half σ) a ≠ (f B).1 := by
  rw [ne_eq,← P.mid_bit hs edge]
  unfold Setup.heightSix sixLevel
  grind only

theorem Setup.center_same (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (edge : P.collar i a b) :
    P.heightSix σ i a = 0 ↔ P.heightSix (toggleAt i σ) i a = 0 := by
  obtain ⟨y,my,_⟩ := edge.2.2.2
  have mi := P.bc_iff.mpr ⟨y,my⟩
  rw [P.center_iff hs edge,P.center_iff ht edge,P.initial_d hs,P.initial_d ht,P.half_mask hs ht,
    P.outer_common_color mi σ (fun k => edge.1 (P.owner_tag k).1)]

theorem Setup.event_center (P : Setup G v x l f c) (hs : P.live σ)
    (edge : P.collar i b d) (ev : P.moveEvent σ d b) : P.heightSix σ i d = 0 := by
  obtain ⟨d0,d6,d3,_⟩ := ev
  have d4 : ¬ stamp (P.history σ d) 4 := fun h =>
    ((P.collar_clock hs (P.collar_symm edge)).sparse 4 h).2 d6
  simp [Setup.heightSix,sixLevel,d0,d3,d4]

/-- 第二份记录的表可以混合。结论也不要求第二份净量非零。 -/
theorem Setup.events_share_center (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (op : P.opposed fs σ i)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8)
    (g : P.gateAt fs i b d) (ev : P.moveEvent σ d b)
    (g' : P.gateAt fs i u z) (ev' : P.moveEvent (toggleAt i σ) z u) : z = d := by
  have count := P.oct_center_count hs ht surface links op nz small
  have k := P.event_center hs (P.actual_gate surface g) ev
  have j := P.event_center ht (P.actual_gate surface g') ev'
  exact P.level_unique hs surface count g.symm k _ _ g'.symm
    ((P.center_same hs ht (P.actual_gate surface g'.symm)).mpr j)

end Xinghan.Joint
