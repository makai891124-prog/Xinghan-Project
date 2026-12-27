import ThirteenBoundaryTable

/-! 在分量外给反对称边权，含内点的边临时补零。 -/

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

noncomputable def maskEdge (J : V → Prop) (W : V → V → Int) (a b : V) :=
  if ¬J a ∧ ¬J b then W a b else 0

theorem mask_skew (J : V → Prop) (k : skew W) : skew (maskEdge J W) := by
  intro a b
  unfold maskEdge
  have := k a b
  grind only

def flatOff (G : Graph V) (J : V → Prop) (W : V → V → Int) :=
  ∀ a b c, G.edge a b → G.edge b c → G.edge c a → ¬J a → ¬J b → ¬J c →
    W a b + W b c + W c a = 0

theorem arc_value (k : flatOff G J W) (t : Face V) (p : G.edge t.1 t.2.1)
    (q : G.edge t.2.1 t.2.2) (r : G.edge t.2.2 t.1) :
    total (arc J M t) W + total (arc J (fun i => ¬M i) t) W =
      total (sides t) (maskEdge J W) := by
  obtain ⟨a,b,c⟩ := t
  have eq := k a b c p q r
  simp only [arc,total_append,draw_value,sides,total_cons,maskEdge,
    show total ([] : List (V × V)) (maskEdge J W) = 0 from rfl]
  grind only

theorem belt_value (k : flatOff G J W)
    (ok : ∀ t ∈ fs, G.edge t.1 t.2.1 ∧ G.edge t.2.1 t.2.2 ∧ G.edge t.2.2 t.1) :
    total (belt fs J M) W + total (belt fs J (fun i => ¬M i)) W =
      total (fs.flatMap sides) (maskEdge J W) := by
  induction fs with
  | nil => rfl
  | cons t fs ih =>
    obtain ⟨a,b,c⟩ := ok t List.mem_cons_self
    have f := arc_value (M := M) k t a b c
    have n := ih (fun _ m => ok _ (List.mem_cons_of_mem _ m))
    simp only [belt_cons,List.flatMap_cons,total_append]
    omega

theorem belt_border (surf : Surface G.edge Y fs) (off : ∀ i, ¬J (Y i))
    (k : flatOff G J W) (sk : skew W) (M : V → Prop) :
    total (belt fs J M) W + total (belt fs J (fun i => ¬M i)) W =
      total (border Y) W := by
  rw [belt_value k surf.1]
  have bd : total (border Y) (maskEdge J W) = total (border Y) W := by
    simp only [border,total_cons,maskEdge,off,not_false_eq_true,and_self,ite_true]
    rfl
  obtain ⟨_,ins,ord⟩ := surf
  have rev : total (ins.map Prod.swap) (maskEdge J W) = -total ins (maskEdge J W) :=
    Ten.sum_opposite (fun e => maskEdge J W e.1 e.2) (mask_skew J sk) ins
  have g : total (fs.flatMap sides) (maskEdge J W) =
      total (border Y ++ ins ++ ins.map Prod.swap) (maskEdge J W) := Ten.perm_sum (ord.map _)
  rw [g,total_append,total_append,rev,bd]
  omega

end Xinghan.Joint.Shore
