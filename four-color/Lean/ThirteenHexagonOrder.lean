import ThirteenHexagonSteps

/-! 其余端点或额外的弦都不能带走非零流量。 -/

namespace Xinghan.Joint.Hexagon

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}


variable {r i₀ : V} {L : List V}

def order (a b c d e r : V) : List (Edge V) := [(a,b),(b,c),(c,d),(d,e),(e,r),(r,a)]

theorem ring.only (p : ring E a b c d e r) (s : small E) (h : point E x) :
    x ∈ [a,b,c,d,e,r] := by
  obtain ⟨l,n,t⟩ := s
  obtain ⟨g,u,v,w,m,j,k⟩ := p
  have y : [a,b,c,d,e,r] ⊆ l := by
    intro i p
    apply t
    simp only [List.mem_cons,List.not_mem_nil] at p
    rcases p with rfl|rfl|rfl|rfl|rfl|rfl|p
    · exact ⟨_,Int.ne_of_gt u⟩
    · exact ⟨_,Int.ne_of_gt v⟩
    · exact ⟨_,Int.ne_of_gt w⟩
    · exact ⟨_,Int.ne_of_gt m⟩
    · exact ⟨_,Int.ne_of_gt j⟩
    · exact ⟨_,Int.ne_of_gt k⟩
    contradiction
  apply Classical.byContradiction
  intro no
  have z := (List.nodup_cons.mpr ⟨no,g⟩).length_le_of_subset
    (show x :: [a,b,c,d,e,r] ⊆ l from List.cons_subset.mpr ⟨t _ h,y⟩)
  exact Nat.not_succ_le_self 6 (Nat.le_trans z n)

theorem ring.table (p : ring E a b c d e r) (q : six E h) (x y : V) :
    0 < flow E x y ↔ (x,y) ∈ order a b c d e r := by
  have only := fun x => p.only (x := x) q.bound
  obtain ⟨_,u,v,w,m,j,k⟩ := p
  simp only [order,List.mem_cons,Prod.mk.injEq,List.not_mem_nil]
  constructor
  · intro z
    have l := only x ⟨y,Int.ne_of_gt z⟩
    simp only [List.mem_cons,List.not_mem_nil] at l
    rcases l with rfl|rfl|rfl|rfl|rfl|rfl|l
    · exact .inl ⟨rfl,q.out_eq z u⟩
    · exact .inr (.inl ⟨rfl,q.out_eq z v⟩)
    · exact .inr (.inr (.inl ⟨rfl,q.out_eq z w⟩))
    · exact .inr (.inr (.inr (.inl ⟨rfl,q.out_eq z m⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨rfl,q.out_eq z j⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl,q.out_eq z k⟩)))))
    contradiction
  grind only

end Xinghan.Joint.Hexagon
