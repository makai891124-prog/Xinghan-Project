import ThirteenHexagonOrder

/-! 无向余边不超过六条也足以限制端点总数。 -/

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

def few (E : List (Edge V)) :=
  ∃ s : List (Edge V), s.length ≤ 6 ∧
    ∀ x y, flow E x y ≠ 0 → (x,y) ∈ s ∨ (y,x) ∈ s

theorem few.small_bound (b : balanced E) (m : few E) : small E := by
  obtain ⟨s,k,r⟩ := m
  let head := fun p : Edge V => if 0 < flow E p.1 p.2 then p.1 else p.2
  refine ⟨s.map head,by rwa [List.length_map],?_⟩
  rintro x ⟨u,g⟩
  obtain ⟨y,n⟩ := outgoing b g
  apply List.mem_map.mpr
  have f := flow_skew E y x
  rcases r _ _ (Int.ne_of_gt n) with a|a
  · exact ⟨_,a,by simp [head,n]⟩
  have h : ¬0 < flow E y x := by omega
  exact ⟨_,a,by simp [head,h]⟩

theorem ring.few (p : ring E a b c d e r) (q : six E h) : few E := by
  refine ⟨order a b c d e r,Nat.le_refl _,?_⟩
  intro x y m
  rw [←p.table q,←p.table q]
  have := flow_skew E y x
  omega

theorem six.complete (q : six E h) (u : 0 < flow E a b) :
    ∃ c d e r, [a,b,c,d,e,r].Nodup ∧
      ∀ x y, 0 < flow E x y ↔ (x,y) ∈ order a b c d e r := by
  obtain ⟨c,d,e,r,f⟩ := q.build_ring u
  exact ⟨c,d,e,r,f.1,f.table q⟩

end Xinghan.Joint.Hexagon
