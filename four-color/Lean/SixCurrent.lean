import SixCoherence
import SixBypass
import SixLift

/-!
# 任意长异侧表的整数余项

余项恰好是两种方向的次数差的十倍。若该差非零且翻动后仍受阻，
一处命中必定消失，还必须在别处有两份起点共享的入口。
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

open Xinghan.Ten (stamp Time Clock Avoid)
variable {u z w y g h : V}

def Setup.opposed (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) :=
  ∀ a b, (a,b) ∈ fs.flatMap (P.collarAt i) →
    ¬ (stamp (P.history σ a) 0 ↔ stamp (P.history σ a) 7)

def Setup.joined (P : Setup G v x l f c) (fs : List (Ten.Face V)) (i : K G v x l c) :=
  ∀ a b d e, (a,b) ∈ fs.flatMap (P.collarAt i) → (d,e) ∈ fs.flatMap (P.collarAt i) →
    Reach (cut G v).edge c a d

theorem Setup.joined_cases (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (one : P.joined fs i) :
    P.synced fs σ i ∨ P.opposed fs σ i := by
  apply or_iff_not_imp_left.mpr
  intro no a b m eq
  exact no (fun d e n => P.ad_sync hs (P.mem_collar surface m).1 eq (one a b d e m n))

def Setup.moveEvent (P : Setup G v x l f c) (σ : Bits G v x l c) (u z : V) :=
  stamp (P.history σ u) 0 ∧ stamp (P.history σ u) 6 ∧
    ¬ stamp (P.history σ u) 3 ∧ stamp (P.history σ z) 3

noncomputable def Setup.flow (P : Setup G v x l f c) (σ : Bits G v x l c) (u z : V) :=
  unitOf (P.moveEvent σ z u) - unitOf (P.moveEvent σ u z)

noncomputable def Setup.axisPot (P : Setup G v x l f c) (σ : Bits G v x l c) (u : V) :=
  Ten.acrossPot (stamp (P.history σ u))

theorem Setup.flow_forward (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (ab : P.collar i a b)
    (p : stamp (P.history σ a) 0) (q : stamp (P.history σ b) 7) :
    P.weight σ a b = P.axisPot σ b - P.axisPot σ a + 10 * P.flow σ a b := by
  have off := (P.collar_pair hs ab).1 0 p
  unfold Setup.weight Setup.axisPot Setup.flow Setup.moveEvent unitOf
  rw [(P.across_step hs go ab p q).lift]
  simp only [p,off,true_and,false_and,ite_false]
  omega

theorem Setup.flow_edge (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (ab : P.collar i a b)
    (op : ¬ (stamp (P.history σ a) 0 ↔ stamp (P.history σ a) 7)) :
    P.weight σ a b - (P.axisPot σ b - P.axisPot σ a) = 10 * P.flow σ a b := by
  have pair := P.collar_pair hs ab
  have u := P.collar_avoid hs ab
  have w := P.collar_avoid hs (P.collar_symm ab)
  by_cases p : stamp (P.history σ a) 0
  · have q := (Ten.seven_edge pair u w).resolve_left (fun k => op (iff_of_true p k))
    rw [P.flow_forward hs go ab p q]
    omega
  · have q := (Ten.zero_edge pair u w).resolve_left p
    have r : stamp (P.history σ a) 7 := byContradiction fun k => op (iff_of_false p k)
    rw [P.weight_skew σ a b,P.flow_forward hs go (P.collar_symm ab) q r]
    unfold Setup.flow
    omega

theorem line_ten (L : List (Ten.Edge V)) (W : V → V → Int) :
    lineSum (fun u z => 10 * W u z) L = 10 * lineSum W L := by
  induction L with
  | nil => rfl
  | cons e l ih =>
    rw [line_cons,line_cons,ih]
    omega

theorem Setup.flow_net (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (op : P.opposed fs σ i) :
    P.net fs σ i = 10 * lineSum (P.flow σ) (fs.flatMap (P.collarAt i)) := by
  let ψ := P.axisPot σ
  let L := fs.flatMap (P.collarAt i)
  have eq : lineSum (fun u z => P.weight σ u z - (ψ z - ψ u)) L =
      lineSum (fun u z => 10 * P.flow σ u z) L := by
    unfold lineSum
    congr 1
    apply List.map_congr_left
    rintro ⟨a,b⟩ m
    exact P.flow_edge hs go (P.mem_collar surface m) (op a b m)
  rw [line_difference,line_ten,P.collar_gradient hs surface i ψ,Int.sub_zero] at eq
  exact (P.collar_sum hs surface i).trans eq

theorem Setup.joined_ten (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (one : P.joined fs i) : 10 ∣ P.net fs σ i := by
  by_cases eq : P.out σ i = σ i
  · rw [P.net_zero fs eq]; exact Int.dvd_zero _
  rcases P.joined_cases hs surface one with same|op
  · rw [P.synced_zero hs surface same]; exact Int.dvd_zero _
  · exact ⟨_,P.flow_net hs surface eq op⟩

theorem Setup.cross_ten (P : Setup G v x l f c)
    (one : ((10 ∣ P.net fs σ i) ∧ (10 ∣ P.net fs (toggleAt j σ) i)) ∨
      ((10 ∣ P.net fs σ j) ∧ (10 ∣ P.net fs (toggleAt i σ) j))) :
    10 ∣ P.crossNet fs σ i j := by
  unfold Setup.crossNet
  rcases one with ⟨p,q⟩|⟨p,q⟩
  · exact Int.dvd_mul_of_dvd_right (Int.dvd_sub q p)
  · exact Int.dvd_mul_of_dvd_left (Int.dvd_sub q p)

theorem Setup.joined_no_minus25 (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs)
    (one : (P.joined fs i ∧ P.live (toggleAt j σ)) ∨ (P.joined fs j ∧ P.live (toggleAt i σ))) :
    P.crossNet fs σ i j ≠ -25 := by
  have div : 10 ∣ P.crossNet fs σ i j := by
    apply P.cross_ten
    rcases one with ⟨p,q⟩|⟨p,q⟩
    · exact .inl ⟨P.joined_ten hs surface p,P.joined_ten q surface p⟩
    · exact .inr ⟨P.joined_ten hs surface p,P.joined_ten q surface p⟩
  omega

/-- 非零净量必有一处真正在表上出现的定向事件。 -/
theorem Setup.flow_event (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (op : P.opposed fs σ i)
    (nz : P.net fs σ i ≠ 0) :
    ∃ b d, P.gateAt fs i b d ∧ P.moveEvent σ d b := by
  have go : P.out σ i ≠ σ i := fun eq => nz (P.net_zero fs eq)
  apply byContradiction
  intro no
  apply nz
  rw [P.flow_net hs surface go op]
  have zero : lineSum (P.flow σ) (fs.flatMap (P.collarAt i)) = 0 := by
    apply SignCube.sum_zero
    rintro ⟨b,d⟩ m
    have p : ¬ P.moveEvent σ d b := fun h => no ⟨b,d,.inl m,h⟩
    have q : ¬ P.moveEvent σ b d := fun h => no ⟨d,b,.inr m,h⟩
    change P.flow σ b d = 0
    simp [Setup.flow,unitOf,p,q]
  rw [zero,Int.mul_zero]

theorem Setup.opposed_gate (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (op : P.opposed fs σ i)
    (gate : P.gateAt fs i u z) :
    P.collar i u z ∧ ¬ (stamp (P.history σ u) 0 ↔ stamp (P.history σ u) 7) := by
  rcases gate with m|m
  · exact ⟨P.mem_collar surface m,op _ _ m⟩
  · have e := P.collar_symm (P.mem_collar surface m)
    refine ⟨e,fun h => op _ _ m ?_⟩
    exact ad_sync_edge (P.collar_pair hs e) (P.collar_avoid hs e)
      (P.collar_avoid hs (P.collar_symm e)) h

/-- 旧入口在另一起点消失。新入口对应同一条前缀，其全部邻接都服从同一规则。 -/
theorem Setup.flow_bypass (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (op : P.opposed fs σ i)
    (nz : P.net fs σ i ≠ 0) :
    ∃ b d z t, P.gateAt fs i b d ∧ P.moveEvent σ d b ∧
      runHit G v x f (P.start σ) 0 b ∧ ¬ runHit G v x f (P.start (toggleAt i σ)) 0 b ∧
      P.gateAt fs i z t ∧ z ≠ b ∧ P.sharedPrefix σ i z ∧ stamp (P.history σ z) 7 ∧
      ∀ r, P.collar i z r → P.portalRule σ z r := by
  have go : P.out σ i ≠ σ i := fun eq => nz (P.net_zero fs eq)
  obtain ⟨b,d,old,event⟩ := P.flow_event hs surface op nz
  have edge := (P.opposed_gate hs surface op old).1
  obtain ⟨d₀,d₆,_,b₃⟩ := And.intro event.1 event.2
  obtain ⟨hits,lost⟩ := P.lost_opening hs ht edge b₃ d₆ d₀
  obtain ⟨z,t,gate,ne,path,rule⟩ := P.across_bypass hs ht surface links go edge b₃ d₆ d₀
  obtain ⟨zt,off⟩ := P.opposed_gate hs surface op gate
  have z₀ := ((P.opening hs zt).1.mp (P.prefix_hits path).1).1
  have z₇ : stamp (P.history σ z) 7 := byContradiction fun n => off (iff_of_false z₀ n)
  exact ⟨b,d,z,t,old,event,hits,lost,gate,ne,path,z₇,fun r m => rule r m z₇⟩

end Xinghan.Joint
