import ThirteenOrderNext

/-! 用两种互斥颜色层交替配对。同侧的配对块互不交叠。 -/

namespace Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {F L R : Bool → V → Prop} {i : Bool}

structure Bands (G : Graph V) (x y : V) (F L R : Bool → V → Prop) : Prop where
  pl : Planar G
  xy : G.edge x y
  left : ∀ i a, L i a → G.edge x a
  right : ∀ i a, R i a → G.edge y a
  row : ∀ i, pairs G (F i) (L i) (R i)
  away : ∀ i a, F i a → a ≠ x ∧ a ≠ y
  split : ∀ i a, F i a → ¬F (!i) a

theorem Bands.swap (m : Bands G x y F L R) : Bands G y x F R L where
  pl := m.pl
  xy := G.symm m.xy
  left := m.right
  right := m.left
  row i := ⟨(m.row i).toLeft,(m.row i).toRight⟩
  away i a t := (m.away i a t).symm
  split := m.split

theorem Bands.inside (m : Bands G x y F L R) (h : L i a) : F i a := by
  obtain ⟨_,_,w,_⟩ := (m.row i).toRight a h
  exact (reverse_walk w).ends

theorem Bands.unique (m : Bands G x y F L R) (h : L i a) (k : L i b)
    (p : Walk G.edge (F i) a b) : a = b := by
  apply Classical.byContradiction
  exact fun n => (m.row i).disjoint h k n p (.start p.ends)

theorem Bands.next (m : Bands G x y F L R) (h : L i a) (k : R i b)
    (p : Walk G.edge (F i) a b) (left : L (!i) c) (right : R (!i) d)
    (ac : G.edge a c) (bd : G.edge b d)
    (r : Walk G.edge (fun j => j ≠ x ∧ j ≠ y ∧ ¬reach G (F i) a j) c d) :
    Walk G.edge (F (!i)) c d := by
  obtain ⟨e,he,u,_⟩ := (m.row (!i)).toRight c left
  obtain ⟨w,hw,v,_⟩ := (m.row (!i)).toLeft d right
  exact next_pair m.pl m.xy (m.left _ _ h) (m.right _ _ k) (m.left _ _ left)
    (m.right _ _ right) (m.right _ _ he) (m.left _ _ hw) ac bd p u v
    (m.away i) (m.away (!i)) (m.split i) r

end Xinghan.Joint.Ordered
