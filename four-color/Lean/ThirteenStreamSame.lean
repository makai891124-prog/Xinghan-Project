import ThirteenStreamCut

/-! 同一侧的两个后继也满足分离。先把其中一条配对路收成公共邻点。 -/

namespace Xinghan.Joint.Stream

open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

theorem same_two (pl : Planar G) (xy : G.edge x y)
    (xa : G.edge x a) (ya : G.edge y a)
    (xb : G.edge x b) (xc : G.edge x c) (yd : G.edge y d) (ye : G.edge y e)
    (ab : G.edge a b) (ac : G.edge a c)
    (p : Walk G.edge A b d) (q : Walk G.edge B c e)
    (left : ∀ i, A i → avoid3 x y a i) (right : ∀ i, B i → avoid3 x y a i)
    (sep : ∀ i, A i → ¬B i) (r : Walk G.edge (avoid3 x y a) b c) : False := by
  obtain ⟨H,S,f,m,n⟩ := fold_walk q
  have sx : ¬S x := fun k => (right x (n x k)).1 rfl
  have sy : ¬S y := fun k => (right y (n y k)).2.1 rfl
  have sa : ¬S a := fun k => (right a (n a k)).2.2 rfl
  have off := fun i h z => sep i h (n i z)
  have sb := off _ (reverse_walk p).ends
  exact two_followers (planarMinor pl f.minor)
    (f.outer _ _ sx sy xy) (f.outer _ _ sx sa xa) (f.outer _ _ sy sa ya)
    (f.outer _ _ sx sb xb) (H.symm (f.front _ _ m sy (G.symm ye)))
    (f.outer _ _ sy (off _ p.ends) yd) (H.symm (f.front _ _ f.root sx (G.symm xc)))
    (f.outer _ _ sa sb ab) (H.symm (f.front _ _ f.root sa (G.symm ac)))
    (outside_walk p f off) (.start (n c f.root)) left right sep
    (reverse_walk (from_fold (reverse_walk r) f sb))

end Xinghan.Joint.Stream
