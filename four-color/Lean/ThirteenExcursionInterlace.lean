import ThirteenExcursionFour

/-! 对非分离无弦圈，圈外两片连通区域的四个不同接触点不能交替出现。 -/

namespace Xinghan.Joint.Excursion

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse
open Xinghan.Joint.Crossing (arm)

variable {K M R : V → Prop} {m n : V}

theorem no_alternation (u : Supports G s) (pl : Planar G)
    (h : peripheral G s (A ++ B ++ C ++ E))
    (ab : Travel G.edge a b A) (bc : Travel G.edge b c B)
    (cd : Travel G.edge c d C) (da : Travel G.edge d a E)
    (p : a ≠ b) (q : b ≠ c) (r : c ≠ d) (f : d ≠ a)
    (one : bridge G S x a c) (two : bridge G T y b d) (g : disjoint S T)
    (o : ∀ i, S i → i ∉ nodes (A ++ B ++ C ++ E))
    (l : ∀ i, T i → i ∉ nodes (A ++ B ++ C ++ E)) : False := by
  have w := h.connected x y (one.left.in_support u one.root) (two.left.in_support u two.root)
    (o _ one.root.1) (l _ two.root.1)
  obtain ⟨X,n,k,z,t,e⟩ := extend_to w one.root two.root.1 o g
  obtain ⟨a₁,i⟩ := segment ab (List.ne_nil_of_length_pos (length_ne ab p))
  obtain ⟨b₁,j⟩ := segment bc (List.ne_nil_of_length_pos (length_ne bc q))
  obtain ⟨c₁,y⟩ := segment cd (List.ne_nil_of_length_pos (length_ne cd r))
  obtain ⟨d₁,v⟩ := segment da (List.ne_nil_of_length_pos (length_ne da f))
  exact interlace u pl a₁ b₁ c₁ d₁ n two.root (four_disjoint h.simple) (four_clear z)
    (four_clear l) t (i.to_part b₁.1) (j.to_part c₁.1) (y.to_part d₁.1) (v.to_part a₁.1)
    ((one.left.to_part a₁.1).grow k) ((one.right.to_part c₁.1).grow k)
    (two.left.to_part b₁.1) (two.right.to_part d₁.1) e

end Xinghan.Joint.Excursion
