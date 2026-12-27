import ThirteenEitherPort

/-!
# 可消去的外端点

给定端点集合 S。若同一对边至多接触一端，进入这一端时的旧项能由
该端与第三点读出，而且沿扇区不变，则所有接触 S 的位置总贡献为零。
这适用于 S 的任意子集，不要求路径或物理边互异。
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

structure Setup.Erasable (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (i : K G v x l c) (S : V → Prop) (M : V → V → Int) : Prop where
  single : ∀ {a b}, P.collar i a b → S b → ¬ S a ∧ ¬ P.sharedAD σ τ b
  read : ∀ {a b y}, P.collar i a b → P.owner y = some i →
    (cut G v).edge y a → (cut G v).edge b y → S b → M b y = P.oldSlot σ τ y a b
  stay : ∀ {u y z}, (cut G v).edge u y → (cut G v).edge y z → (cut G v).edge z u →
    P.owner u ≠ some i → P.owner y = some i → P.owner z = some i → S u → M u y = M u z

variable {S T : V → Prop} {M : V → V → Int}

theorem Setup.Erasable.subset (h : P.Erasable σ τ i S M)
    (sub : ∀ a, T a → S a) : P.Erasable σ τ i T M where
  single e t := ⟨mt (sub _) (h.single e (sub _ t)).1,(h.single e (sub _ t)).2⟩
  read e m n k t := h.read e m n k (sub _ t)
  stay e f g j k l t := h.stay e f g j k l (sub _ t)

theorem Setup.erase_ports (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    P.Erasable σ τ i (P.eitherPort σ τ) (P.eitherMark σ τ) where
  single e h :=
    ⟨P.either_unique hs ht same same' (P.collar_symm e) h,P.either_off h⟩
  read e m n k h := (P.either_end hs ht go go' same same' diff e m n k).trans (ite_eq_left h)
  stay e f g j k l _ := P.either_stay hs ht go go' e f g j k l

noncomputable def Setup.kept (P : Setup G v x l f c) (σ τ : Bits G v x l c)
    (S : V → Prop) (y a b : V) : Int :=
  if S a ∨ S b then 0 else P.oldSlot σ τ y a b

noncomputable def Setup.appearances (P : Setup G v x l f c) (fs : List (Face V))
    (i : K G v x l c) (S : V → Prop) :=
  lineSum (fun a _ => unitOf (S a)) (fs.flatMap (P.collarAt i))

theorem Setup.kept_total (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (h : P.Erasable σ τ i S M) :
    tipSum (P.kept σ τ S) (fs.flatMap (P.tips i)) = -4 * P.innerSum fs σ i true := by
  let W (a y) := if P.owner a ≠ some i ∧ P.owner y = some i ∧ S a then M a y else 0
  let R (a y) := W a y - W y a
  have cancel : tipSum (fun y a b => R b y - R a y) (fs.flatMap (P.tips i)) = 0 := by
    apply P.tip_balance surface i R
    · intro a b
      unfold R
      omega
    · intro a b oa ob
      simp [R,W,oa,ob]
    · intro u y z uy yz zu off my mz
      by_cases k : S u
      · simp [R,W,off,my,mz,k,h.stay uy yz zu off my mz k]
      simp [R,W,off,my,mz,k]
  have step {y a b} (mem : (y,a,b) ∈ fs.flatMap (P.tips i)) :
      P.kept σ τ S y a b + (R b y - R a y) = P.oldSlot σ τ y a b := by
    obtain ⟨_,my,ya,by',ab⟩ := P.tip_spec surface mem
    have oa : P.owner a ≠ some i := fun m => ab.1 (P.owner_tag m).1
    have ob : P.owner b ≠ some i := fun m => ab.2.1 (P.owner_tag m).1
    by_cases t : S b
    · simp [Setup.kept,t,(h.single ab t).1,R,W,my,oa,ob,h.read ab my ya by' t]
    by_cases s : S a
    · have r := h.read (P.collar_symm ab) my ((cut G v).symm by') ((cut G v).symm ya) s
      rw [P.old_swap hs ht ab] at r
      simp [Setup.kept,s,t,R,W,my,oa,ob,r]
    simp [Setup.kept,s,t,R,W,my,oa,ob]
  have eq (L : List (Face V)) (sub : L ⊆ fs.flatMap (P.tips i)) :
      tipSum (P.kept σ τ S) L + tipSum (fun y a b => R b y - R a y) L =
      tipSum (P.oldSlot σ τ) L := by
    induction L with
    | nil => simp [tipSum]
    | cons e L ih =>
      obtain ⟨y,a,b⟩ := e
      have k := step (sub List.mem_cons_self)
      have r := ih (fun _ g => sub (List.mem_cons_of_mem _ g))
      simp only [tipSum,List.map_cons,List.sum_cons] at r ⊢
      omega
  have t := eq _ (fun _ m => m)
  rw [cancel,Int.add_zero,P.old_sum hs ht surface go go' same same'] at t
  exact t

end Xinghan.Joint
