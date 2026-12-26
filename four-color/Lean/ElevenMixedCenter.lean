import ElevenUnique

/-!
# 混合表中的唯一异侧中心

把六级势的第 0 级和邻接它的第 1 级、第 5 级压到四级圈的接缝，
每个异侧第 0 级的出发点占用两条边，另计入同侧边数。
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

def downFour (n : Int) := if n = 0 then 0 else n - 1

theorem downFour_step (a b r : Int)
    (s : 0 ≤ a ∧ a ≤ 5) (t : 0 ≤ b ∧ b ≤ 5)
    (h : -1 ≤ 6*r+b-a ∧ 6*r+b-a ≤ 1) (ne : ¬ (a = 0 ∧ b = 0)) :
    let j := 4*r + downFour b - downFour a
    let n := unitOf (a = 0) + unitOf (b = 0)
    j + n ≤ 1 ∧ -j + n ≤ 1 := by
  simp only [downFour,unitOf]
  split <;> split <;> omega

def Setup.darkCenter (P : Setup G v x l f c) (σ : Bits G v x l c) (i : K G v x l c) (u : V) :=
  ¬ P.alignedAt σ u ∧ P.heightSix σ i u = 0

noncomputable def Setup.darkCount (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) :=
  lineSum (fun a _ => unitOf (P.darkCenter σ i a)) (fs.flatMap (P.collarAt i))

theorem Setup.center_step (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (go : P.out σ i ≠ σ i)
    (ab : P.collar i a b) (op : ¬ P.alignedAt σ a) :
    let j := 4 * P.flow σ a b + downFour (P.heightSix σ i b) - downFour (P.heightSix σ i a)
    let n := unitOf (P.heightSix σ i a = 0) + unitOf (P.heightSix σ i b = 0)
    j + n ≤ 1 ∧ -j + n ≤ 1 := by
  have ba := P.collar_symm ab
  have u := P.collar_avoid hs ab
  have w := P.collar_avoid hs ba
  have pa := unit_nonneg (P.dualHit σ i a)
  have pb := unit_nonneg (P.dualHit σ i b)
  apply downFour_step _ _ _ (P.height_range σ i a) (P.height_range σ i b)
  · change -1 ≤ P.jumpSix σ i a b ∧ P.jumpSix σ i a b ≤ 1
    by_cases p : stamp (P.history σ a) 0
    · have q := (Ten.seven_edge (P.collar_pair hs ab) u w).resolve_left
        (fun t => op (iff_of_true p t))
      have h := P.jumpSix_forward hs ht go ab p q
      unfold Setup.gateLoad at h
      omega
    · have q := (Ten.zero_edge (P.collar_pair hs ab) u w).resolve_left p
      have r : stamp (P.history σ a) 7 := byContradiction fun t => op (iff_of_false p t)
      have h := P.jumpSix_forward hs ht go ba q r
      have rev : P.jumpSix σ i a b = -P.jumpSix σ i b a := by unfold Setup.jumpSix Setup.flow; omega
      unfold Setup.gateLoad at h
      omega
  · rintro ⟨x,y⟩
    exact (P.collar_pair hs ab).1 0 ((P.center_iff hs ab).mp x).1 ((P.center_iff hs ba).mp y).1

theorem Setup.center_budget (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) :
    4 * (P.outerSum fs σ i).natAbs + 2 * P.darkCount fs σ i + P.sameCount fs σ i ≤
      ((fs.flatMap (P.collarAt i)).length : Int) := by
  let k (u : V) := unitOf (P.alignedAt σ u)
  let m (u : V) := unitOf (P.darkCenter σ i u)
  let ψ u := if P.alignedAt σ u then 0 else downFour (P.heightSix σ i u)
  have bound (L : List (Ten.Edge V)) (sub : L ⊆ fs.flatMap (P.collarAt i)) :
      let r := 4 * lineSum (P.drift σ) L + lineSum (fun u w => ψ w - ψ u) L
      let n := 2 * lineSum (fun u _ => m u) L + lineSum (fun a b => m b - m a) L +
        lineSum (fun u _ => k u) L
      r + n ≤ (L.length : Int) ∧ -r + n ≤ (L.length : Int) := by
    induction L with
    | nil => exact ⟨Int.le_refl _,Int.le_refl _⟩
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      have g : (a,b) ∈ fs.flatMap (P.collarAt i) := sub List.mem_cons_self
      have ab := P.mem_collar surface g
      have tail := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      simp only [line_cons,List.length_cons,ψ,k,m,Setup.darkCenter] at tail ⊢
      by_cases op : P.alignedAt σ a
      · have al := (P.align_iff hs ab).mp op
        simp only [Setup.drift,op,al,ite_true,not_true_eq_false,false_and] at tail ⊢
        rw [show unitOf False = 0 by simp [unitOf],show unitOf True = 1 by simp [unitOf]]
        omega
      have al := mt (P.align_iff hs ab).mpr op
      simp only [Setup.drift,op,al,ite_false,not_false_eq_true,true_and] at tail ⊢
      rw [show unitOf False = 0 by simp [unitOf]]
      have h := P.center_step hs ht go ab op
      omega
  have r := bound _ (fun _ m => m)
  rw [P.collar_gradient hs surface i ψ,P.collar_gradient hs surface i m] at r
  unfold Setup.sameCount Setup.darkCount Setup.outerSum
  unfold k m at r
  omega


theorem Setup.event_dark (P : Setup G v x l f c) (hs : P.live σ)
    (edge : P.collar i b d) (ev : P.moveEvent σ d b) : P.darkCenter σ i d := by
  refine ⟨fun same => ?_,P.event_center hs edge ev⟩
  exact ((P.collar_clock hs (P.collar_symm edge)).sparse 6 ev.2.1).1 (same.mp ev.1)

theorem Setup.mixed_center_count (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (nonop : ¬ P.opposed fs σ i) (nz : P.net fs σ i ≠ 0)
    (small : (fs.flatMap (P.collarAt i)).length ≤ 8) : P.darkCount fs σ i = 1 := by
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have out : P.outerSum fs σ i ≠ 0 := by
    have := (P.only_outer_eight hs surface go small).2
    omega
  obtain ⟨b,d,bd,e,ev⟩ := P.outer_event surface out
  have lo : 1 ≤ P.darkCount fs σ i :=
    (P.flagCount_one (P.darkCenter σ i) hs surface bd.symm (P.event_dark hs e ev)).1
  obtain ⟨u,n⟩ := not_forall.mp nonop
  obtain ⟨z,h⟩ := not_forall.mp n
  obtain ⟨m,yes⟩ := Classical.not_imp.mp h
  have al : P.alignedAt σ u := not_not.mp yes
  have adj := P.mem_collar surface m
  have az := (P.align_iff hs adj).mp al
  have same := P.flagCount_one (P.alignedAt σ) hs surface (.inl m) al
  have ge : 2 ≤ P.sameCount fs σ i := by
    unfold Setup.sameCount
    apply byContradiction
    intro bad
    have eq := same.2 (by omega) _ _ (.inr m) az
    exact (valid (pin := lanePin x l) P.proper σ).1 _ _ adj.2.2.1 (congrArg _ eq.symm)
  have upper := P.center_budget hs ht surface go
  omega

end Xinghan.Joint
