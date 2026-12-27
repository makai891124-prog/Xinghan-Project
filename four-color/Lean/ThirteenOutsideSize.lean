import ThirteenSplitChanges

/-!
# 从包含关系得到严格递增的自然数

删去内层分量后，原来可达的点仍可达。外门旁的一个目标分量顶点
则从不可达变成可达。只对有限支撑表计数，不要求全图顶点类型有限。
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


noncomputable def Setup.outsideSize (P : Setup G v x l f c) (i : K G v x l c) :=
  (l.filter fun u => decide (P.ext i u)).length

theorem larger_filter {X : Type} {S T : X → Prop} (L : List X)
    (sub : ∀ u, S u → T u) :
    (L.filter fun u => decide (S u)).length ≤ (L.filter fun u => decide (T u)).length ∧
    (∀ w ∈ L, ¬ S w → T w →
      (L.filter fun u => decide (S u)).length < (L.filter fun u => decide (T u)).length) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨le,lt⟩ := ih
    have h : S a → T a := sub a
    simp only [List.filter_cons,List.mem_cons,decide_eq_true_eq]
    by_cases s : S a
    · simp only [s,h s,ite_true,List.length_cons]
      exact ⟨by omega,by
        rintro w (rfl|m) n t
        · contradiction
        · have := lt w m n t; omega⟩
    by_cases t : T a
    · simp only [s,t,ite_false,ite_true,List.length_cons]
      exact ⟨by omega,fun _ _ _ _ => by omega⟩
    simp only [s,t,ite_false]
    exact ⟨le,by
      rintro w (rfl|m) n k
      · contradiction
      · exact lt w m n k⟩

theorem Setup.outside_increases (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs)
    (door : P.door fs σ i a) (mw : P.owner w = some j)
    (hidden : ¬ P.ext i w) (ji : j ≠ i) :
    P.outsideSize i < P.outsideSize j := by
  have sub : ∀ z, P.ext i z → P.ext j z := by
    intro z way
    exact Fixed.stay_inside way (fun _ h k =>
      hidden (P.ext_tag h (P.owner_tag k).2 (P.owner_tag mw).2))
  obtain ⟨left,_,d,g⟩ := door
  obtain ⟨_,_,_,y,my,ya,_⟩ := P.actual_gate surface g
  have next := P.extend_out (sub a left) ((cut G v).symm ya)
    (fun n => ji (Option.some.inj (n.symm.trans my)))
  exact (larger_filter l sub).2 y (P.finite.2 _ _ ya).1
    (fun h => P.ext_out h my) next

theorem Setup.deeper_change (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs)
    (h : P.swapped fs σ τ i a b) (c : P.splitChanges σ τ i) :
    ∃ j ∈ P.bc, σ j ≠ τ j ∧ P.outsideSize i < P.outsideSize j := by
  obtain ⟨_,_,k,mk,_,w,_,ki,_,_,d,_,_,kw,hide,_⟩ := c
  exact ⟨k,mk,d,P.outside_increases surface h.2.1 kw hide ki⟩

end Xinghan.Joint
