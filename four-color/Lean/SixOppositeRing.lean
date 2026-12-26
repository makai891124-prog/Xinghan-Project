import SixRing
import SixOpposite

/-!
# 真实分量上的异侧六步闭走

时刻 0、7 不在同一侧时，每个公共第三点都分别提供一条门条件。
六条边的方向保留。若按反向识别出同一个时刻模式，原来的环和为负十。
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

theorem Setup.across_step (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (ab : P.collar i a b)
    (a₀ : stamp (P.history σ a) 0) (b₇ : stamp (P.history σ b) 7) :
    Across (stamp (P.history σ a)) (stamp (P.history σ b)) :=
  ⟨(P.collar_clock hs ab).sparse,(P.collar_clock hs (P.collar_symm ab)).sparse,
    P.collar_avoid hs ab,P.collar_avoid hs (P.collar_symm ab),P.collar_pair hs ab,
    a₀,b₇,P.shared_gate hs ab go a₀ b₇⟩

theorem Setup.across_six (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (ab : P.collar i a b) (bd : P.collar i b d)
    (de : P.collar i d e) (eg : P.collar i e g) (gh : P.collar i g h) (ha : P.collar i h a)
    (a₀ : stamp (P.history σ a) 0) (a₇ : ¬ stamp (P.history σ a) 7) :
    AcrossSix (stamp (P.history σ a)) (stamp (P.history σ b)) (stamp (P.history σ d))
      (stamp (P.history σ e)) (stamp (P.history σ g)) (stamp (P.history σ h)) := by
  have next {u z r : V} (uz : P.collar i u z) (zr : P.collar i z r)
      (u0 : stamp (P.history σ u) 0) (u7 : ¬ stamp (P.history σ u) 7) :
      stamp (P.history σ z) 7 ∧ stamp (P.history σ r) 0 ∧ ¬ stamp (P.history σ r) 7 := by
    have p := P.collar_pair hs uz
    have q := P.collar_pair hs zr
    have z7 := (Ten.seven_edge p (P.collar_avoid hs uz) (P.collar_avoid hs zr)).resolve_left u7
    have r0 := (Ten.zero_edge q (P.collar_avoid hs zr)
      (P.collar_avoid hs (P.collar_symm zr))).resolve_left (p.1 0 u0)
    exact ⟨z7,r0,q.1 7 z7⟩
  obtain ⟨b₇,d₀,d₇⟩ := next ab bd a₀ a₇
  obtain ⟨e₇,g₀,g₇⟩ := next de eg d₀ d₇
  have h₇ := (next gh ha g₀ g₇).1
  exact ⟨P.across_step hs go ab a₀ b₇,P.across_step hs go (P.collar_symm bd) d₀ b₇,
    P.across_step hs go de d₀ e₇,P.across_step hs go (P.collar_symm eg) g₀ e₇,
    P.across_step hs go gh g₀ h₇,P.across_step hs go (P.collar_symm ha) a₀ h₇⟩

def Setup.opposite6 (P : Setup G v x l f c) (σ : Bits G v x l c) (a b d e g h : V) :=
  AcrossForm (stamp (P.history σ a)) (stamp (P.history σ b)) (stamp (P.history σ d))
    (stamp (P.history σ e)) (stamp (P.history σ g)) (stamp (P.history σ h))

theorem Setup.opposite6_value (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.ring6 fs i a b d e g h)
    (pattern : P.opposite6 σ a b d e g h ∨ P.opposite6 σ d b a h g e) :
    P.net fs σ i = 10 ∨ P.net fs σ i = -10 := by
  rw [P.ring6_sum hs surface R]
  exact Ten.AcrossChoice.ten pattern

theorem Setup.opposite6_pattern (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.ring6 fs i a b d e g h)
    (nz : P.net fs σ i ≠ 0) (a₀ : stamp (P.history σ a) 0)
    (a₇ : ¬ stamp (P.history σ a) 7) :
    ∃ r t u w y z, P.ring6 fs i r t u w y z ∧
      (P.opposite6 σ r t u w y z ∨ P.opposite6 σ u t r z y w) := by
  obtain ⟨ab,bd,de,eg,gh,ha⟩ := P.ring6_edges surface R
  have go : P.out σ i ≠ σ i := fun eq => nz (P.net_zero fs eq)
  have c := P.across_six hs go ab bd de eg gh ha a₀ a₇
  rw [P.ring6_sum hs surface R] at nz
  rcases c.reduced nz with p|p|p
  · exact ⟨_,_,_,_,_,_,R,p⟩
  · exact ⟨_,_,_,_,_,_,P.rotate6 (P.rotate6 R),p⟩
  · exact ⟨_,_,_,_,_,_,P.rotate6 (P.rotate6 (P.rotate6 (P.rotate6 R))),p⟩

theorem Setup.opposite6_ten (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (R : P.ring6 fs i a b d e g h)
    (nz : P.net fs σ i ≠ 0) (a₀ : stamp (P.history σ a) 0)
    (a₇ : ¬ stamp (P.history σ a) 7) : P.net fs σ i = 10 ∨ P.net fs σ i = -10 := by
  obtain ⟨_,_,_,_,_,_,Q,p⟩ := P.opposite6_pattern hs surface R nz a₀ a₇
  exact P.opposite6_value hs surface Q p

end Xinghan.Joint
