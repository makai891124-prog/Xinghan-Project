import ThirteenHexagonSix

/-! 若已有一个四圈，第三个同色点的两处邻边均无法接入。 -/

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

theorem six.next (q : six E h) (u : 0 < flow E a b) : ∃ c, 0 < flow E b c :=
  outgoing q.even (reverse_flow (Int.ne_of_gt u))

theorem six.prev (q : six E h) (u : 0 < flow E a b) : ∃ c, 0 < flow E c a := by
  obtain ⟨c,m⟩ := back_in q.even u
  exact ⟨c,by rw [flow_skew]; omega⟩

theorem six.out_eq (q : six E h) (u : 0 < flow E a b) (v : 0 < flow E a c) : b = c :=
  (q.thin a).unique q.even q.one u v

theorem six.in_eq (q : six E h) (u : 0 < flow E b a) (v : 0 < flow E c a) : b = c :=
  (q.thin a).unique_in q.even q.one u v

theorem not_reverse (u : 0 < flow E a b) (v : 0 < flow E b c) : a ≠ c := by
  rintro rfl
  have := flow_skew E b a
  omega

theorem six.two (q : six E h) (u : 0 < flow E a b) (v : 0 < flow E b c) : h a = h c :=
  (Bool.eq_not_of_ne (q.colors _ _ (Int.ne_of_gt u))).trans
    (Bool.eq_not_of_ne (q.colors _ _ (Int.ne_of_gt v)).symm).symm

theorem six.extra (q : six E h) (a c : V) : ∃ x, point E x ∧ h x = h a ∧ x ≠ a ∧ x ≠ c := by
  obtain ⟨l,e,n,p⟩ := q.triple (h a)
  apply Classical.byContradiction
  intro no
  have u : l ⊆ [a,c] := by
    intro x m
    have := p _ m
    simp only [List.mem_cons,List.not_mem_nil]
    exact or_iff_not_imp_left.mpr fun k => .inl (Classical.byContradiction
      fun r => no ⟨x,this.1,this.2,k,r⟩)
  have := n.length_le_of_subset u
  rw [e] at this
  exact Nat.not_succ_le_self 2 this

end Xinghan.Joint.Hexagon
