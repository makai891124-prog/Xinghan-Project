import ThirteenErasable

/-!
# 选择任意可消去的入口，准确扣掉每个符号的出现数

按有向起点计算 C。删去所有接触这些入口的面角恰好各减去 C 个正单位和负单位。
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

variable {S : V → Prop} {M : V → V → Int}

noncomputable def Setup.keepCount (P : Setup G v x l f c) (fs : List (Face V))
    (σ τ : Bits G v x l c) (i : K G v x l c) (S : V → Prop) (dir : Bool) :=
  ((fs.flatMap (P.tips i)).filter fun t =>
    decide (orient dir (P.kept σ τ S t.1 t.2.1 t.2.2) = -1)).length

theorem Setup.kept_count (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (h : P.Erasable σ τ i S M) (dir : Bool) :
    2 * (P.keepCount fs σ τ i S dir : Int) =
      P.rest fs σ τ i + 4 * orient dir (P.innerSum fs σ i true) - 2 * P.appearances fs i S := by
  let K := P.kept σ τ S
  let F (a : V) := unitOf (S a)
  let C (a _ : V) := unitOf (¬ P.sharedAD σ τ a)
  let W (a b : V) := C a b - F a - F b
  let test (t : Face V) := decide (orient dir (K t.1 t.2.1 t.2.2) = -1)
  have one {y a b} (m : (y,a,b) ∈ fs.flatMap (P.tips i)) :
      2 * unitOf (orient dir (K y a b) = -1) = W a b - orient dir (K y a b) := by
    obtain ⟨_,my,ya,by',ab⟩ := P.tip_spec surface m
    by_cases hb : S b
    · have g := h.single ab hb
      have off := mt (P.shared_iff hs ht ab).mp g.2
      simp [K,W,F,C,Setup.kept,g.1,off,hb,unitOf,orient]
    by_cases ha : S a
    · have g := h.single (P.collar_symm ab) ha
      simp [K,W,F,C,Setup.kept,hb,ha,g.2,unitOf,orient]
    by_cases on' : P.sharedAD σ τ a
    · simp [K,W,F,C,Setup.kept,hb,ha,on',P.old_common hs ht ab on',unitOf,orient]
    have u := P.old_unit hs ht go go' same same' diff ab my ya by' on'
    simp only [K,W,F,C,Setup.kept,hb,ha,on',or_self,not_false_eq_true,unitOf,ite_false,ite_true]
    unfold orient
    split <;> split <;> omega
  have sum (L : List (Face V)) (sub : L ⊆ fs.flatMap (P.tips i)) :
      2 * ((L.filter test).length : Int) = tipSum (fun _ => W) L -
      orient dir (tipSum K L) := by
    induction L with
    | nil => simp [tipSum,orient]
    | cons t L ih =>
      obtain ⟨y,a,b⟩ := t
      have v := one (sub List.mem_cons_self)
      have r := ih (fun _ g => sub (List.mem_cons_of_mem _ g))
      have e : ((((y,a,b) :: L).filter test).length : Int) =
          (L.filter test).length + unitOf (orient dir (K y a b) = -1) := by
        simp only [List.filter_cons,test,decide_eq_true_eq,unitOf]
        split <;> simp
      rw [e]
      simp only [tipSum,List.map_cons,List.sum_cons] at r ⊢
      cases dir <;> simp only [orient,ite_true,Bool.false_eq_true,ite_false] at v r ⊢ <;> omega
  have weight (L : List (Ten.Edge V)) : lineSum W L =
      lineSum C L - 2 * lineSum (fun a _ => F a) L - lineSum (fun a b => F b - F a) L := by
    induction L with
    | nil => simp [lineSum]
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      simp only [line_cons,W]
      unfold W at ih
      omega
  have t := sum _ (fun _ m => m)
  unfold K at t
  rw [P.tip_forget_sum i fs W,P.kept_total hs ht surface go go' same same' h,weight,
    P.collar_gradient hs surface i F] at t
  unfold Setup.keepCount Setup.rest Setup.appearances
  unfold test K C F at t
  cases dir <;> simp only [orient,ite_true,Bool.false_eq_true,ite_false] at t ⊢ <;> omega

theorem Setup.erased_each_sign (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (h : P.Erasable σ τ i S M) (dir : Bool) :
    (P.keepCount fs σ τ i S dir : Int) + P.appearances fs i S =
      ((P.losses fs σ τ i dir).length : Int) := by
  have := P.kept_count hs ht surface go go' same same' diff h dir
  have := P.old_count hs ht surface go go' same same' diff dir
  omega

theorem Setup.erase_budget (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (h : P.Erasable σ τ i S M) :
    4 * (P.innerSum fs σ i true).natAbs + 2 * P.appearances fs i S ≤ P.rest fs σ τ i := by
  have k := P.kept_count hs ht surface go go' same same' diff h true
  have r := P.kept_count hs ht surface go go' same same' diff h false
  simp only [orient,ite_true,Bool.false_eq_true,ite_false] at k r
  omega

end Xinghan.Joint
