import ThirteenRawFront

/-!
# 原始 0、2、4 的整表计数

仅计余位。分母二来自对边的两个方向。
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


open Xinghan.Ten (Face)

noncomputable def Setup.rawCount (P : Setup G v x l f c)
    (fs : List (Face V)) (σ τ : Bits G v x l c) (i : K G v x l c)
    (n : Nat) (q : Bool) :=
  tipSum (P.rawTick σ τ n q) (fs.flatMap (P.tips i))

theorem Setup.raw_positions (P : Setup G v x l f c)
    (fs : List (Face V)) (σ τ : Bits G v x l c) (i : K G v x l c)
    (n : Nat) (q : Bool) :
    P.rawCount fs σ τ i n q = (((fs.flatMap (P.tips i)).filter fun t =>
      decide (¬ P.sharedAD σ τ t.2.1 ∧ (P.slotRead σ τ false t.1 t.2.1 t.2.2).natAbs = n ∧
        stamp (P.history σ (if q then t.2.1 else t.2.2)) 0)).length : Int) := by
  unfold Setup.rawCount
  generalize fs.flatMap (P.tips i) = L
  induction L with
  | nil => simp [tipSum]
  | cons e L ih =>
    simp only [tipSum,List.map_cons,List.sum_cons,List.filter_cons,
      decide_eq_true_eq,Setup.rawTick,unitOf] at ih ⊢
    rw [ih]
    cases q <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;>
      split <;> first | omega | (simp only [List.length_cons]; omega)

theorem Setup.tip_source (P : Setup G v x l f c)
    (i : K G v x l c) (fs : List (Face V)) (S : V → Prop) :
    tipSum (fun _ a _ => unitOf (S a)) (fs.flatMap (P.tips i)) = P.appearances fs i S :=
  P.tip_forget_sum i fs (fun a _ => unitOf (S a))

theorem Setup.tip_target (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (i : K G v x l c) (S : V → Prop) :
    tipSum (fun _ _ b => unitOf (S b)) (fs.flatMap (P.tips i)) = P.appearances fs i S := by
  rw [P.tip_forget_sum i fs (fun _ b => unitOf (S b))]
  have k (L : List (Edge V)) : lineSum (fun _ b => unitOf (S b)) L =
      lineSum (fun a _ => unitOf (S a)) L + lineSum (fun a b => unitOf (S b) - unitOf (S a)) L := by
    induction L with
    | nil => simp [lineSum]
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      simp only [line_cons,ih]
      omega
  rw [k,P.collar_gradient hs surface i (fun a => unitOf (S a)),Int.add_zero]
  rfl

theorem Setup.raw_tally (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    RawSheet (P.rest fs σ τ i) 0 (-4 * P.innerSum fs σ i true)
      (P.appearances fs i (P.faintA σ τ)) (P.appearances fs i (P.faintA σ τ))
      (P.appearances fs i (P.faintD σ τ)) (P.appearances fs i (P.faintD σ τ))
      (P.rawCount fs σ τ i) := by
  have tally (L : List (Face V)) (sub : L ⊆ fs.flatMap (P.tips i)) :
      RawSheet (tipSum (fun _ a _ => unitOf (¬ P.sharedAD σ τ a)) L)
        (tipSum (fun _ a b => P.rawPot σ τ a - P.rawPot σ τ b) L)
        (tipSum (P.kept σ τ (P.faint σ τ)) L)
        (tipSum (fun _ a _ => unitOf (P.faintA σ τ a)) L)
        (tipSum (fun _ _ b => unitOf (P.faintA σ τ b)) L)
        (tipSum (fun _ a _ => unitOf (P.faintD σ τ a)) L)
        (tipSum (fun _ _ b => unitOf (P.faintD σ τ b)) L)
        (fun n q => tipSum (P.rawTick σ τ n q) L) := by
    induction L with
    | nil => simp [RawSheet,tipSum]
    | cons e L ih =>
      obtain ⟨y,a,b⟩ := e
      have mem : (y,a,b) ∈ fs.flatMap (P.tips i) := sub List.mem_cons_self
      obtain ⟨_,my,ya,by',ab⟩ := P.tip_spec surface mem
      have u := P.raw_book hs ht go go' same same' diff ab my ya by'
      unfold Setup.book at u
      exact u.add (ih (fun _ m => sub (List.mem_cons_of_mem _ m)))
  have h := tally _ (fun _ k => k)
  have grad : tipSum (fun _ a b => P.rawPot σ τ a - P.rawPot σ τ b)
      (fs.flatMap (P.tips i)) = 0 := by
    let F u := -P.rawPot σ τ u
    have e : (fun (_ a b : V) => P.rawPot σ τ a - P.rawPot σ τ b) =
        (fun _ a b => F b - F a) := by funext _ a b; unfold F; omega
    rw [e,P.tip_forget_sum i fs (fun a b => F b - F a),P.collar_gradient hs surface i F]
  rw [grad,P.kept_total hs ht surface go go' same same' (P.erase_faint hs ht go go' same same' diff),
    P.tip_source i fs (fun a => ¬ P.sharedAD σ τ a),
    P.tip_source i fs (P.faintA σ τ),P.tip_target hs surface i (P.faintA σ τ),
    P.tip_source i fs (P.faintD σ τ),P.tip_target hs surface i (P.faintD σ τ)] at h
  exact h

end Xinghan.Joint
