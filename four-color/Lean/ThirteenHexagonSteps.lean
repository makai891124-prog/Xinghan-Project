import ThirteenHexagonSquare

/-! 沿任意正向边续走，第六步第一次回到起点。 -/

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

def ring (E : List (Edge V)) (a b c d e r : V) :=
  [a,b,c,d,e,r].Nodup ∧ 0 < flow E a b ∧ 0 < flow E b c ∧ 0 < flow E c d ∧
    0 < flow E d e ∧ 0 < flow E e r ∧ 0 < flow E r a

theorem six.six_steps (q : six E h) (u : 0 < flow E a b) (v : 0 < flow E b c)
    (w : 0 < flow E c d) (m : 0 < flow E d e)
    (n : 0 < flow E e r) (p : 0 < flow E r x) : x = a := by
  have t := not_reverse u v
  have f := not_reverse w m
  have g := q.no_square u v w m
  have ca := q.two u v
  have ce := q.two w m
  have ex := q.two n p
  have pa : point E a := ⟨_,Int.ne_of_gt u⟩
  have pc : point E c := ⟨_,Int.ne_of_gt w⟩
  have pe : point E e := ⟨_,Int.ne_of_gt n⟩
  have px : point E x := ⟨_,reverse_flow (Int.ne_of_gt p)⟩
  have eq : x ∈ [a,c,e] := by
    refine q.exhaust rfl (by simp [t,f,g]) px ?_
    intro i z
    simp only [List.mem_cons,List.not_mem_nil] at z
    grind only
  have := not_reverse n p
  have := q.no_square w m n p
  simp only [List.mem_cons,List.not_mem_nil] at eq
  grind only

theorem six.build_ring (q : six E h) (u : 0 < flow E a b) :
    ∃ c d e r, ring E a b c d e r := by
  obtain ⟨c,v⟩ := q.next u
  obtain ⟨d,w⟩ := q.next v
  obtain ⟨e,m⟩ := q.next w
  obtain ⟨r,n⟩ := q.next m
  obtain ⟨x,p⟩ := q.next n
  obtain rfl := q.six_steps u v w m n p
  refine ⟨c,d,e,r,?_,u,v,w,m,n,p⟩
  have := not_reverse u v
  have := not_reverse v w
  have := not_reverse w m
  have := not_reverse m n
  have := not_reverse n p
  have := not_reverse p u
  have := q.two u v
  have := q.two v w
  have := q.two w m
  have := q.two m n
  have := q.colors _ _ (Int.ne_of_gt u)
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
  grind only

end Xinghan.Joint.Hexagon
