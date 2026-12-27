import ThirteenMeetingsForce

/-! 无弦圈中每个点的两位圈上邻点唯一。共用两条相接的边便迫使两圈有完全相同的顶点集。 -/

namespace Xinghan.Joint.Meetings

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse Xinghan.Joint.Excursion
open Xinghan.Joint.FillRim (triangular)
variable {K M R : V → Prop} {m n : V}

theorem two_used (h : peripheral G s D) (x₀ : along D x)
    (m : along D a) (n : along D b) (e : G.edge x a) (f : G.edge x b)
    (k : a ≠ b) (t : along D i) (l : G.edge x i) : i = a ∨ i = b := by
  obtain ⟨y,z,_,_,_,p⟩ := around h x₀
  have := p a m e
  have := p b n f
  have := p i t l
  grind only

theorem include_of_corner (u : Supports G s) (pl : Planar G) (g : broad G s)
    (h : peripheral G s D) (l : peripheral G s E)
    (x₀ : common D (along E) x) (m : common D (along E) a)
    (n : common D (along E) b) (e : G.edge x a) (f : G.edge x b) (k : a ≠ b) :
    ∀ i, along D i → along E i := by
  obtain ⟨y,z,p,q,_,_⟩ := around h x₀.1
  have tr := h.closed.choose_spec
  have read {i} (t : along D i) (w : G.edge x i) : along E i :=
    (two_used h x₀.1 m.1 n.1 e f k t w).elim (fun t => t.symm ▸ m.2) (fun t => t.symm ▸ n.2)
  exact forced u pl g h l x₀.2 p q (read (arrived tr p) (Eliminate.travel_uses tr _ _ p))
    (read (at_source q) (G.symm (Eliminate.travel_uses tr _ _ q)))

theorem same_of_corner (u : Supports G s) (pl : Planar G) (g : broad G s)
    (h : peripheral G s D) (l : peripheral G s E)
    (x₀ : common D (along E) x) (m : common D (along E) a)
    (n : common D (along E) b) (e : G.edge x a) (f : G.edge x b) (k : a ≠ b) :
    along D = along E := by
  have p := include_of_corner u pl g h l x₀ m n e f k
  have q := include_of_corner u pl g l h (And.symm x₀) (And.symm m) (And.symm n) e f k
  exact funext fun i => propext ⟨p i,q i⟩

end Xinghan.Joint.Meetings
