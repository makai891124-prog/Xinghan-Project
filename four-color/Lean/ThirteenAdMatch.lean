import ThirteenAdPair

/-! 对同一批自由 BC 边先作几何配对，不读中间块和时间方向。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}

variable {ι κ : Bits G v x l c' → Bits G v x l c}
variable {c'' : V → Color} {R : Panel G v x l f c''}
variable {ι' κ' : Bits G v x l c'' → Bits G v x l c}
variable {p₀ q₀ : Bool}

open Xinghan.Ten (Face Edge sides)
open Xinghan.Flux (Surface)
variable {fs : List (Face V)}


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two Walk)

variable {θ : Bool}


variable {ts : List (Joined V)}

noncomputable def Panel.mobileEdges (P : Panel G v x l f c) (e : Edge V) :=
  decide (P.loosePair e.1 e.2)

noncomputable def Panel.looseTurns (P : Panel G v x l f c) (fs : List (Face V)) :=
  (fs.flatMap rotateThree).filter (P.mobileEdges ∘ cornerEdge)

def Panel.pairedTurns (P : Panel G v x l f c) (fs : List (Face V)) (ts : List (Joined V)) :=
  (P.looseTurns fs).Perm (ts.flatMap Joined.both)

theorem Panel.no_rim_pair (P : Panel G v x l f c) (k : Seat) :
    ¬ (P.frame (x k)).mobileBC := by
  intro m
  have free := P.frame_free.mpr (Or.inr m)
  exact free (tag_pin _ _ (.inr ⟨k,rfl⟩))

theorem Panel.filter_mobile (P : Panel G v x l f c) (ys : List (Edge V)) :
    (ys.map Prod.swap).filter P.mobileEdges = (ys.filter P.mobileEdges).map Prod.swap := by
  have e : P.mobileEdges ∘ Prod.swap = P.mobileEdges := by
    funext i
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => decide_eq_true (And.symm (of_decide_eq_true h : P.loosePair i.2 i.1)),
      fun h => decide_eq_true (And.symm (of_decide_eq_true h : P.loosePair i.1 i.2))⟩
  rw [List.filter_map,e]

theorem Panel.pair_mobile (P : Panel G v x l f c) (surf : Surface (cut G v).edge x fs) :
    ∃ ts, P.pairedTurns fs ts := by
  obtain ⟨_,inside,h⟩ := surf
  have rim : (border x).filter P.mobileEdges = [] := by
    simp [border,mobileEdges,loosePair,P.no_rim_pair]
  have order := h.filter P.mobileEdges
  rw [List.filter_append,List.filter_append,rim,P.filter_mobile,List.nil_append,
    ←rotate_edges,List.filter_map] at order
  exact pair_edges _ _ order

theorem Panel.loose_mem (P : Panel G v x l f c) :
    (a,b,d) ∈ P.looseTurns fs ↔ CyclicFace fs a b d ∧ P.loosePair a b := by
  rw [looseTurns,List.mem_filter,rotate_mem]
  exact and_congr_right fun _ => ⟨of_decide_eq_true,decide_eq_true⟩

theorem Panel.paired_mem (P : Panel G v x l f c) (p : P.pairedTurns fs ts)
    {e : Joined V} (m : e ∈ ts) :
    CyclicFace fs e.src e.dst e.left ∧ CyclicFace fs e.dst e.src e.right ∧
    P.loosePair e.src e.dst := by
  have a := (P.loose_mem.mp (p.mem_iff.mpr (List.mem_flatMap.mpr
    (show ∃ z ∈ ts, (e.src,e.dst,e.left) ∈ Joined.both z from ⟨e,m,List.mem_cons_self⟩))))
  have b := (P.loose_mem.mp (p.mem_iff.mpr (List.mem_flatMap.mpr
    (show ∃ z ∈ ts, (e.dst,e.src,e.right) ∈ Joined.both z from
      ⟨e,m,List.mem_cons_of_mem _ List.mem_cons_self⟩))))
  exact ⟨a.1,b.1,a.2⟩

end Xinghan.Joint
