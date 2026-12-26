import SixSync
import SixRing

/-!
# 同侧六步闭走必有相邻三个指定记录

有向和先化为三个差分项。只要有一项非零，其两端分别为 047 与 037，
共享的中间角只能取 15 或 26。两种顺序都保留在原有向面表上。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (runHit)
open Xinghan.Twin (K)
open Xinghan.Ten (Time Stamp Sparse Pair Avoid stamp height recent winding)
open Xinghan.TenLocal (norm)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color}
  {σ : Bits G v x l c} {i : K G v x l c} {a b : V}

open Xinghan.Flux (Surface)
variable {fs : List (Ten.Face V)} {d e g h : V}


def Setup.turn6 (P : Setup G v x l f c) (fs : List (Ten.Face V)) (i : K G v x l c)
    (a b d e g h : V) : Prop :=
  P.ring6 fs i a b d e g h ∨ P.ring6 fs i a h g e d b

def Setup.sector6 (P : Setup G v x l f c) (fs : List (Ten.Face V)) (σ : Bits G v x l c)
    (i : K G v x l c) (a b d e g h : V) : Prop :=
  P.turn6 fs i a b d e g h ∧
  Ten.middle (stamp (P.history σ a)) 4 ∧
  ((stamp (P.history σ b) 1 ∧ stamp (P.history σ b) 5) ∨
   (stamp (P.history σ b) 2 ∧ stamp (P.history σ b) 6)) ∧
  Ten.middle (stamp (P.history σ d)) 3 ∧
  stamp (P.history σ g) 0 ∧ stamp (P.history σ g) 7

theorem Setup.turn6_edges (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (R : P.turn6 fs i a b d e g h) :
    P.collar i a b ∧ P.collar i b d ∧ P.collar i d e ∧ P.collar i e g ∧
      P.collar i g h ∧ P.collar i h a := by
  rcases R with R|R
  · exact P.ring6_edges surface R
  obtain ⟨ah,hg,ge,ed,db,ba⟩ := P.ring6_edges surface R
  exact ⟨P.collar_symm ba,P.collar_symm db,P.collar_symm ed,
    P.collar_symm ge,P.collar_symm hg,P.collar_symm ah⟩

theorem Setup.sync_next (P : Setup G v x l f c) (hs : P.live σ)
    (ab : P.collar i a b) (bd : P.collar i b d)
    (a₀ : stamp (P.history σ a) 0) (a₇ : stamp (P.history σ a) 7) :
    stamp (P.history σ d) 0 ∧ stamp (P.history σ d) 7 :=
  Ten.same_side_other (P.collar_pair hs ab) (P.collar_pair hs bd)
    (P.collar_avoid hs bd) (P.collar_avoid hs (P.collar_symm bd)) a₀ a₇

theorem Setup.sync_span (P : Setup G v x l f c) (hs : P.live σ)
    (ab : P.collar i a b) (bd : P.collar i b d)
    (a₀ : stamp (P.history σ a) 0) (a₇ : stamp (P.history σ a) 7) :
    P.weight σ a b + P.weight σ b d = P.syncPot σ d - P.syncPot σ a +
      5 * ((P.syncX σ a - P.syncX σ d) * P.syncH σ b) := by
  obtain ⟨d₀,d₇⟩ := P.sync_next hs ab bd a₀ a₇
  have db := P.collar_symm bd
  rw [P.weight_skew σ b d,P.sync_weight hs ab a₀ a₇,P.sync_weight hs db d₀ d₇,
    P.syncH_zero hs ab a₀ a₇,P.syncH_zero hs db d₀ d₇,Int.sub_mul,Int.mul_zero]
  omega

theorem Setup.sync_sum (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.ring6 fs i a b d e g h)
    (a₀ : stamp (P.history σ a) 0) (a₇ : stamp (P.history σ a) 7) :
    P.net fs σ i = 5 * ((P.syncX σ a - P.syncX σ d) * P.syncH σ b +
      (P.syncX σ d - P.syncX σ g) * P.syncH σ e +
      (P.syncX σ g - P.syncX σ a) * P.syncH σ h) := by
  obtain ⟨ab,bd,de,eg,gh,ha⟩ := P.ring6_edges surface R
  obtain ⟨d₀,d₇⟩ := P.sync_next hs ab bd a₀ a₇
  obtain ⟨g₀,g₇⟩ := P.sync_next hs de eg d₀ d₇
  have first := P.sync_span hs ab bd a₀ a₇
  have next := P.sync_span hs de eg d₀ d₇
  have last := P.sync_span hs gh ha g₀ g₇
  rw [P.ring6_sum hs surface R]
  omega

theorem Setup.sync_sector_at (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.turn6 fs i a b d e g h)
    (a₀ : stamp (P.history σ a) 0) (a₇ : stamp (P.history σ a) 7)
    (a₄ : stamp (P.history σ a) 4) (d₄ : ¬ stamp (P.history σ d) 4)
    (hb : P.syncH σ b ≠ 0) : P.sector6 fs σ i a b d e g h := by
  obtain ⟨ab,bd,de,eg,_,_⟩ := P.turn6_edges surface R
  obtain ⟨d₀,d₇⟩ := P.sync_next hs ab bd a₀ a₇
  have g₀₇ := P.sync_next hs de eg d₀ d₇
  have uv := P.collar_pair hs ab
  have vw := P.collar_pair hs bd
  have am : Ten.middle (stamp (P.history σ a)) 4 := by
    rcases Ten.same_side_form (P.collar_clock hs ab).sparse (P.collar_avoid hs ab) a₀ a₇ with m|m|m
    · exact ((by decide : ¬ ((4 : Time) = 0 ∨ 4 = (7 : Time))) ((m 4).mp a₄)).elim
    · exact ((by decide : ¬ ((4 : Time) = 0 ∨ (4 : Time) = 3 ∨ (4 : Time) = 7)) ((m 4).mp a₄)).elim
    · exact m
  have b₄ := uv.1 4 a₄
  rw [P.syncH_of_not_four hs bd b₄] at hb
  have ⟨b₃,apart⟩ := not_not.mp (fun m : ¬ (¬ stamp (P.history σ b) 3 ∧
    ¬ (stamp (P.history σ b) 2 ↔ stamp (P.history σ b) 5)) => hb (ite_eq_right m))
  have low : stamp (P.history σ b) 1 ∨ stamp (P.history σ b) 2 :=
    (uv.2 1).resolve_left (by unfold recent; rw [am,am,am]; decide)
      |>.imp_right fun h => h.resolve_right b₃
  have bclock := (P.collar_clock hs bd).sparse
  have dclock := (P.collar_clock hs de).sparse
  have d₃ : stamp (P.history σ d) 3 := by
    by_cases b₂ : stamp (P.history σ b) 2
    · have b₅ : ¬ stamp (P.history σ b) 5 := fun k => apart (iff_of_true b₂ k)
      have win : stamp (P.history σ d) 3 ∨ stamp (P.history σ d) 4 ∨ stamp (P.history σ d) 5 :=
        (vw.2 3).resolve_left (not_or.mpr ⟨b₃,not_or.mpr ⟨b₄,b₅⟩⟩)
      exact win.resolve_right (not_or.mpr ⟨d₄,fun k => (dclock 5 k).2 d₇⟩)
    · have win : stamp (P.history σ d) 2 ∨ stamp (P.history σ d) 3 ∨ stamp (P.history σ d) 4 :=
        (vw.2 2).resolve_left (not_or.mpr ⟨b₂,not_or.mpr ⟨b₃,b₄⟩⟩)
      exact (win.resolve_left (dclock 0 d₀).2).resolve_right d₄
  have dm : Ten.middle (stamp (P.history σ d)) 3 := by
    rcases Ten.same_side_form dclock (P.collar_avoid hs de) d₀ d₇ with m|m|m
    · exact ((by decide : ¬ ((3 : Time) = 0 ∨ 3 = (7 : Time))) ((m 3).mp d₃)).elim
    · exact m
    · exact (d₄ ((m 4).mpr (.inr (.inl rfl)))).elim
  refine ⟨R,am,?_,dm,g₀₇⟩
  have hi : stamp (P.history σ b) 5 ∨ stamp (P.history σ b) 6 :=
    ((vw.2 4).resolve_right (by unfold recent; rw [dm,dm,dm]; decide)).resolve_left b₄
  rcases low with b₁|b₂
  · exact .inl ⟨b₁,byContradiction fun n => apart (iff_of_false (bclock 1 b₁).1 n)⟩
  · exact .inr ⟨b₂,hi.resolve_left (fun m => apart (iff_of_true b₂ m))⟩

theorem Setup.sync_sector_one (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.ring6 fs i a b d e g h)
    (a₀ : stamp (P.history σ a) 0) (a₇ : stamp (P.history σ a) 7)
    (term : (P.syncX σ a - P.syncX σ d) * P.syncH σ b ≠ 0) :
    ∃ a b d e g h, P.sector6 fs σ i a b d e g h := by
  obtain ⟨ab,bd,de,_⟩ := P.ring6_edges surface R
  obtain ⟨d₀,d₇⟩ := P.sync_next hs ab bd a₀ a₇
  have hb : P.syncH σ b ≠ 0 := fun z => term (by rw [z,Int.mul_zero])
  rw [P.syncX_four hs ab a₀,P.syncX_four hs de d₀] at term
  by_cases m : stamp (P.history σ a) 4
  · have off : ¬ stamp (P.history σ d) 4 := fun e => term (by simp [e,m])
    exact ⟨_,_,_,_,_,_,P.sync_sector_at hs surface (.inl R) a₀ a₇ m off hb⟩
  · have on : stamp (P.history σ d) 4 := byContradiction fun n => term (by simp [n,m])
    have rev : P.turn6 fs i d b a h g e := .inr (P.rotate6 (P.rotate6 R))
    exact ⟨_,_,_,_,_,_,P.sync_sector_at hs surface rev d₀ d₇ on m hb⟩

theorem Setup.sync_sector (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.ring6 fs i a b d e g h)
    (a₀ : stamp (P.history σ a) 0) (a₇ : stamp (P.history σ a) 7)
    (nz : P.net fs σ i ≠ 0) : ∃ a b d e g h, P.sector6 fs σ i a b d e g h := by
  obtain ⟨ab,bd,de,eg,_,_⟩ := P.ring6_edges surface R
  obtain ⟨d₀,d₇⟩ := P.sync_next hs ab bd a₀ a₇
  obtain ⟨g₀,g₇⟩ := P.sync_next hs de eg d₀ d₇
  have D := P.rotate6 (P.rotate6 R)
  have G := P.rotate6 (P.rotate6 D)
  apply byContradiction
  intro no
  have one := not_not.mp (mt (P.sync_sector_one hs surface R a₀ a₇) no)
  have two := not_not.mp (mt (P.sync_sector_one hs surface D d₀ d₇) no)
  have three := not_not.mp (mt (P.sync_sector_one hs surface G g₀ g₇) no)
  rw [P.sync_sum hs surface R a₀ a₇,one,two,three] at nz
  exact nz (by decide)

end Xinghan.Joint
