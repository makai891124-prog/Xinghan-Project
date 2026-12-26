import TenDivide

/-!
# 在同侧对边重新测量内项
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

theorem Setup.align_iff (P : Setup G v x l f c) (hs : P.live σ) (ab : P.collar i a b) :
    P.alignedAt σ a ↔ P.alignedAt σ b :=
  ⟨ad_sync_edge (P.collar_pair hs ab) (P.collar_avoid hs ab)
    (P.collar_avoid hs (P.collar_symm ab)),
   ad_sync_edge (P.collar_pair hs (P.collar_symm ab))
    (P.collar_avoid hs (P.collar_symm ab)) (P.collar_avoid hs ab)⟩

noncomputable def Setup.sameDet (P : Setup G v x l f c) (σ : Bits G v x l c) (a b : V) :=
  if P.alignedAt σ a then P.syncDet σ a b else 0

theorem Setup.both_fields (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (ab : P.collar i a b) :
    P.weight σ a b - (P.blendPot σ b - P.blendPot σ a) - 10 * P.drift σ a b =
      5 * P.sameDet σ a b := by
  simp only [Setup.drift,Setup.blendPot,Setup.sameDet,← P.align_iff hs ab]
  by_cases h : P.alignedAt σ a
  · simp only [h,ite_true,Setup.syncDet]
    rcases P.coincide hs ab h with p|p
    · rw [P.sync_weight hs ab p.1 p.2]; omega
    · rw [P.weight_skew σ a b,P.sync_weight hs (P.collar_symm ab) p.1 p.2]; omega
  · simp only [h,ite_false]
    have := P.flow_edge hs go ab h
    omega

theorem Setup.inner_on_collar (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) :
    lineSum (P.sameDet σ) (fs.flatMap (P.collarAt i)) = 2 * P.innerSum fs σ i true := by
  have h : lineSum (fun a b => P.weight σ a b - (P.blendPot σ b - P.blendPot σ a) -
        10 * P.drift σ a b) (fs.flatMap (P.collarAt i)) =
      lineSum (fun a b => 5 * P.sameDet σ a b) (fs.flatMap (P.collarAt i)) := by
    unfold lineSum
    congr 1
    apply List.map_congr_left
    rintro ⟨a,b⟩ m
    exact P.both_fields hs go (P.mem_collar surface m)
  rw [line_difference,line_difference,line_five,line_ten,
    P.collar_gradient hs surface i (P.blendPot σ)] at h
  have net : lineSum (P.weight σ) (fs.flatMap (P.collarAt i)) = P.net fs σ i :=
    (P.collar_sum hs surface i).symm
  have balance := P.integer_balance hs surface go true
  unfold Setup.outerSum at balance
  omega

noncomputable def Setup.insidePot (P : Setup G v x l f c) (σ : Bits G v x l c) (a : V) : Int :=
  if P.alignedAt σ a then
    if stamp (P.history σ a) 0 then 1 - 2 * P.syncX σ a else 2 * P.syncH σ a
  else 0

noncomputable def Setup.insideJump (P : Setup G v x l f c) (σ : Bits G v x l c) (a b : V) :=
  4 * P.sameDet σ a b - (P.insidePot σ b - P.insidePot σ a)

theorem Setup.det_sign (P : Setup G v x l f c) (hs : P.live σ) (ab : P.collar i a b)
    (a₀ : stamp (P.history σ a) 0) (a₇ : stamp (P.history σ a) 7) :
    P.insideJump σ a b = -1 ∨ P.insideJump σ a b = 1 := by
  have on' : P.alignedAt σ a := iff_of_true a₀ a₇
  have onb := (P.align_iff hs ab).mp on'
  have b₀ := (P.collar_pair hs ab).1 0 a₀
  simp only [Setup.insideJump,Setup.sameDet,Setup.syncDet,Setup.insidePot,
    on',onb,a₀,b₀,ite_true,ite_false,P.syncH_zero hs ab a₀ a₇,Int.mul_zero,
    P.syncX_four hs ab a₀]
  unfold Setup.syncH
  split <;> split <;> decide

theorem Setup.inside_bound (P : Setup G v x l f c) (hs : P.live σ) (ab : P.collar i a b) :
    let n := unitOf (P.alignedAt σ a);
    -n ≤ P.insideJump σ a b ∧ P.insideJump σ a b ≤ n := by
  by_cases h : P.alignedAt σ a
  · simp only [unitOf,h,ite_true]
    rcases P.coincide hs ab h with p|p
    · have := P.det_sign hs ab p.1 p.2
      omega
    · have := P.det_sign hs (P.collar_symm ab) p.1 p.2
      have k := (P.align_iff hs ab).mp h
      simp only [Setup.insideJump,Setup.sameDet,h,k,ite_true,Setup.syncDet] at this ⊢
      omega
  · have k := mt (P.align_iff hs ab).mpr h
    simp [unitOf,Setup.insideJump,Setup.sameDet,Setup.insidePot,h,k]

noncomputable def Setup.sameCount (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) :=
  lineSum (fun a _ => unitOf (P.alignedAt σ a)) (fs.flatMap (P.collarAt i))

theorem Setup.eight_inner (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) :
    8 * (P.innerSum fs σ i true).natAbs ≤ P.sameCount fs σ i := by
  let q := fun (a _ : V) => unitOf (P.alignedAt σ a)
  have bound (L : List (Ten.Edge V)) (sub : L ⊆ fs.flatMap (P.collarAt i)) :
      let j := 4 * lineSum (P.sameDet σ) L -
        lineSum (fun a b => P.insidePot σ b - P.insidePot σ a) L;
      -lineSum q L ≤ j ∧ j ≤ lineSum q L := by
    induction L with
    | nil => exact ⟨Int.le_refl _,Int.le_refl _⟩
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      have hit : (a,b) ∈ fs.flatMap (P.collarAt i) := sub List.mem_cons_self
      have h := P.inside_bound hs (P.mem_collar surface hit)
      have rest := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      simp only [line_cons,q,Setup.insideJump] at h rest ⊢
      omega
  have b := bound _ (fun _ m => m)
  rw [P.inner_on_collar hs surface go,P.collar_gradient hs surface i (P.insidePot σ)] at b
  change _ ≤ lineSum q _
  omega

end Xinghan.Joint
