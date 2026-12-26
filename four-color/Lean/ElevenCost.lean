import ElevenLedger

/-!
# 任意混合表上的合计长度与命中数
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

theorem Setup.mixed_four (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) :
    4 * (P.outerSum fs σ i).natAbs + 2 * P.oldCount fs σ i ≤
      ((fs.flatMap (P.collarAt i)).length : Int) := by

  let k u := unitOf (runHit G v x f (P.start σ) 0 u)
  let ψ u := if P.alignedAt σ u then 0 else P.levelFour σ u
  have bound (L : List (Ten.Edge V)) (sub : L ⊆ fs.flatMap (P.collarAt i)) :
      let r := 4 * lineSum (P.drift σ) L + lineSum (fun u w => ψ w - ψ u) L
      let n := 2 * lineSum (fun u _ => k u) L + lineSum (fun u w => k w - k u) L
      r + n ≤ (L.length : Int) ∧ -r + n ≤ (L.length : Int) := by
    induction L with
    | nil => exact ⟨Int.le_refl _,Int.le_refl _⟩
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      have m : (a,b) ∈ fs.flatMap (P.collarAt i) := sub List.mem_cons_self
      have ab := P.mem_collar surface m
      have ba := P.collar_symm ab
      have u := P.collar_avoid hs ab
      have w := P.collar_avoid hs ba
      have tail := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      simp only [line_cons,List.length_cons,ψ,k] at tail ⊢
      by_cases op : P.alignedAt σ a
      · have al := (P.align_iff hs ab).mp op
        simp only [Setup.drift,op,al,ite_true] at tail ⊢
        rcases P.coincide hs ab op with p|p
        · have off : ¬ runHit G v x f (P.start σ) 0 a := fun t => ((P.opening hs ab).1.mp t).1 p.1
          unfold unitOf at tail ⊢
          simp only [off,ite_false] at tail ⊢
          split <;> omega
        · have off : ¬ runHit G v x f (P.start σ) 0 b := fun t => ((P.opening hs ba).1.mp t).1 p.1
          unfold unitOf at tail ⊢
          simp only [off,ite_false] at tail ⊢
          split <;> omega
      have al := mt (P.align_iff hs ab).mpr op
      simp only [Setup.drift,op,al,ite_false] at tail ⊢
      by_cases p : stamp (P.history σ a) 0
      · have q := (Ten.seven_edge (P.collar_pair hs ab) u w).resolve_left
          (fun t => op (iff_of_true p t))
        have h := P.jumpFour_forward hs go ab p q
        omega
      · have q := (Ten.zero_edge (P.collar_pair hs ab) u w).resolve_left p
        have r : stamp (P.history σ a) 7 := byContradiction fun t => op (iff_of_false p t)
        have h := P.jumpFour_forward hs go ba q r
        have rev : P.flow σ b a = -P.flow σ a b := by unfold Setup.flow; omega
        omega
  have r := bound _ (fun _ m => m)
  rw [P.collar_gradient hs surface i ψ,P.collar_gradient hs surface i k] at r
  unfold Setup.oldCount Setup.outerSum
  unfold k at r
  omega

theorem Setup.mixed_six (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) :
    6 * (P.outerSum fs σ i).natAbs + P.sameCount fs σ i ≤
      ((fs.flatMap (P.collarAt i)).length : Int) := by

  let k (u : V) := unitOf (P.alignedAt σ u)
  let ψ u := if P.alignedAt σ u then 0 else sixLevel (stamp (P.history σ u)) (P.dualHit σ i u)
  have bound (L : List (Ten.Edge V)) (sub : L ⊆ fs.flatMap (P.collarAt i)) :
      let r := 6 * lineSum (P.drift σ) L + lineSum (fun u w => ψ w - ψ u) L
      let n := lineSum (fun u _ => k u) L
      r + n ≤ (L.length : Int) ∧ -r + n ≤ (L.length : Int) := by
    induction L with
    | nil => exact ⟨Int.le_refl _,Int.le_refl _⟩
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      have m : (a,b) ∈ fs.flatMap (P.collarAt i) := sub List.mem_cons_self
      have ab := P.mem_collar surface m
      have ba := P.collar_symm ab
      have u := P.collar_avoid hs ab
      have w := P.collar_avoid hs ba
      have tail := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      simp only [line_cons,List.length_cons,ψ,k] at tail ⊢
      by_cases op : P.alignedAt σ a
      · have al := (P.align_iff hs ab).mp op
        simp only [Setup.drift,op,al,ite_true,unitOf] at tail ⊢
        omega
      have al := mt (P.align_iff hs ab).mpr op
      simp only [Setup.drift,op,al,ite_false] at tail ⊢
      have pa := unit_nonneg (P.dualHit σ i a)
      have pb := unit_nonneg (P.dualHit σ i b)
      rw [show unitOf False = 0 by simp [unitOf]]
      by_cases p : stamp (P.history σ a) 0
      · have q := (Ten.seven_edge (P.collar_pair hs ab) u w).resolve_left
          (fun t => op (iff_of_true p t))
        have h := P.jumpSix_forward hs ht go ab p q
        unfold Setup.jumpSix Setup.gateLoad at h
        omega
      · have q := (Ten.zero_edge (P.collar_pair hs ab) u w).resolve_left p
        have r : stamp (P.history σ a) 7 := byContradiction fun t => op (iff_of_false p t)
        have h := P.jumpSix_forward hs ht go ba q r
        unfold Setup.jumpSix Setup.gateLoad at h
        have rev : P.flow σ b a = -P.flow σ a b := by unfold Setup.flow; omega
        omega
  have r := bound _ (fun _ m => m)
  rw [P.collar_gradient hs surface i ψ] at r
  unfold Setup.sameCount Setup.outerSum
  unfold k at r
  omega

theorem Setup.joint_budget (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) :
    6 * (P.outerSum fs σ i).natAbs + 8 * (P.innerSum fs σ i true).natAbs ≤
      (fs.flatMap (P.collarAt i)).length := by
  have := P.eight_inner hs surface go
  have := P.mixed_six hs ht surface go
  omega

end Xinghan.Joint
