import SharedHex
import SharedParity

/-!
# 两条对角线的连通约束

第五时刻的 AD 连通性沿路传递第四时刻的根命中。
非零环和要求这一对角线断开，因此另一条 BC 对角线一定接通。
这与四位取等时要求一端固定而另一端自由直接冲突。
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

theorem Setup.follow_hit (P : Setup G v x l f c) (hs : P.live σ)
    (way : Reach (cut G v).edge (P.half σ) b e)
    (hb : runHit G v x f (P.start σ) 4 b) : runHit G v x f (P.start σ) 4 e := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  have eq := fun u => last_support (u := u) P.wheel P.finite s.1 ch P.pair hs.1
  apply (eq e).mpr
  have base := (eq b).mp hb
  induction way with
  | start => exact base
  | step walk edge _ ih =>
    have tr := edge.elim (fun a => a.1) (fun a => (cut G v).symm a.1)
    have same := edge.elim (fun a => a.2) (fun a => a.2.symm)
    exact ih.step (.inl tr) ⟨(P.finite.2 _ _ tr).2,fun bad => ih.ends.2 (same.trans bad)⟩

theorem Setup.split_masks (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.ring fs i a b d e)
    (div : P.divided σ a b d e) :
    mask (P.half σ) a = (f B).1 ∧ mask (P.half σ) a = mask (P.half σ) d ∧
    mask (P.half σ) b = mask (P.half σ) e ∧ mask (P.half σ) a ≠ mask (P.half σ) b ∧
    ¬ Reach (cut G v).edge (P.half σ) b e := by
  obtain ⟨ab,bd,de,ea⟩ := P.ring_edges surface R
  obtain ⟨_,_,_,_,mid,b₀,e₀,diff⟩ := div
  have ma := (P.mid_bit hs ab).mp (mid.imp And.left And.left)
  have md := (P.mid_bit hs de).mp (mid.imp And.right And.right).symm
  have mb := mt (P.mid_bit hs bd).mpr (not_or.mpr b₀)
  have me := mt (P.mid_bit hs ea).mpr (not_or.mpr e₀)
  have be : mask (P.half σ) b = mask (P.half σ) e := by
    cases h : mask (P.half σ) b <;> cases k : mask (P.half σ) e <;>
      cases q : (f B).1 <;> simp_all only [ne_eq,not_true_eq_false,Bool.false_eq_true,Bool.true_eq_false]
  refine ⟨ma,ma.trans md.symm,be,(fun eq => mb (eq.symm.trans ma)),?_⟩
  intro path
  have eq := iff_iff_eq.mp (show runHit G v x f (P.start σ) 4 b ↔ runHit G v x f (P.start σ) 4 e from
    ⟨P.follow_hit hs path,P.follow_hit hs (Reduction.reverse_walk path)⟩)
  exact diff (by unfold Setup.hitFour; rw [eq])

theorem Setup.middle_bridge (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.ring fs i a b d e)
    (div : P.divided σ a b d e) : Reach (cut G v).edge (P.half σ) a d := by
  obtain ⟨_,ad,be,ne,miss⟩ := P.split_masks hs surface R div
  exact (P.hex_ring surface R (P.half σ) ad be ne).resolve_right miss

theorem Setup.no_tight (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (mi : i ∈ P.bc) : ¬ P.tight fs := by
  intro tight
  obtain ⟨s,a,b,d,e,load,R,div,ca,bd⟩ := P.normal_ring surface tight mi
  have law := P.diagonal_law surface tight mi load R div ca bd
  have same := tag_eq (lanePin x l) (P.middle_bridge (tight.1 s) surface R div)
  rcases P.one_middle bad tight mi ca bd law with ⟨off,_,on⟩|⟨off,_,on⟩
  · simp [off,on] at same
  · simp [off,on] at same

theorem Setup.four_exit (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (sq : ∀ k ∈ P.bc, P.square fs k)
    (no : P.noEcho) (four : P.bc.length = 4) : DoubleUse G v := by
  apply byContradiction
  intro bad
  have tight := P.tight_bad bad surface sq no four
  cases eq : P.bc with
  | nil => simp [eq] at four
  | cons i tail => exact P.no_tight bad surface (i := i) (by simp [eq]) tight

end Xinghan.Joint
