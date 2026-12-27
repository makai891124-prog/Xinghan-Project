import ThirteenBoundaryUnique

/-! 已知两端均在分量外，指定中心的单对净次数与完整邻边表完全相同。 -/

namespace Xinghan.Joint.Shore

open Xinghan.Joint.Stream Pulse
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

theorem point_value (J : V → Prop) (u x i j : V) (k : J u) (p : ¬J a) (q : ¬J b) :
    total (draw J (fun d => d = u) x i j) (unitEdge a b) =
      total (traceAt u x i j) (unitEdge a b) := by
  rw [draw_value,trace_sum]
  unfold unitEdge unitOf
  grind only

theorem point_flow (fs : List (Face V)) (k : J u) (p : ¬J a) (q : ¬J b) :
    flow (belt fs J (fun d => d = u)) a b = flow (linkTable fs u) a b := by
  unfold flow
  induction fs with
  | nil => rfl
  | cons t fs ih =>
    simp only [belt_cons,table_cons,arc,around,total_append,ih,point_value _ _ _ _ _ k p q]

theorem isolate_pair (E : List (Edge V)) (x y : V)
    (k : ∀ a b, (a,b) ∈ E → (M a ↔ a = x) ∧ (N a ↔ a = y) ∧
      (M b ↔ b = x) ∧ (N b ↔ b = y)) : flux E M N = flow E x y := by
  apply total_on
  intro i j p
  obtain ⟨a,b,c,d⟩ := k i j p
  simp only [between,unitEdge,a,b,c,d]

end Xinghan.Joint.Shore
