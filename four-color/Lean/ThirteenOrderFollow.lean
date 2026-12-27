import ThirteenOrderOverlap

/-! 两个后继若分属不同的配对块，收缩后与前一块组成三个公共邻点。 -/

namespace Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

theorem two_followers (pl : Planar G) (xy : G.edge x y)
    (xa : G.edge x a) (ya : G.edge y a)
    (xb : G.edge x b) (yc : G.edge y c) (yd : G.edge y d) (xe : G.edge x e)
    (ab : G.edge a b) (ac : G.edge a c)
    (p : Walk G.edge A b d) (q : Walk G.edge B c e)
    (left : ∀ i, A i → avoid3 x y a i) (right : ∀ i, B i → avoid3 x y a i)
    (sep : ∀ i, A i → ¬B i) (r : Walk G.edge (avoid3 x y a) b c) : False := by
  obtain ⟨H,U,g,du,sub⟩ := fold_walk p
  have keep := fun i h => left i (sub i h)
  have nx : ¬ U x := fun h => (keep _ h).1 rfl
  have ny : ¬ U y := fun h => (keep _ h).2.1 rfl
  have na : ¬ U a := fun h => (keep _ h).2.2 rfl
  have ns := fun i t h => sep i (sub i h) t
  have nc := ns c (reverse_walk q).ends
  have r' := from_fold r g nc
  obtain ⟨I,W,f,ew,vw⟩ := fold_walk (outside_walk q g ns)
  have stay := fun i h => right i (vw i h)
  have mx : ¬ W x := fun h => (stay _ h).1 rfl
  have my : ¬ W y := fun h => (stay _ h).2.1 rfl
  have ma : ¬ W a := fun h => (stay _ h).2.2 rfl
  have mb : ¬ W b := fun h => sep b (sub _ g.root) (vw _ h)
  have bx := f.outer _ _ mb mx (g.front _ _ g.root nx (G.symm xb))
  have by' := f.outer _ _ mb my (g.front _ _ du ny (G.symm yd))
  have cx := f.front _ _ ew mx (g.outer _ _ (ns _ q.ends) nx (G.symm xe))
  have cy := f.front _ _ f.root my (g.outer _ _ nc ny (G.symm yc))
  have ba := f.outer _ _ mb ma (g.front _ _ g.root na (G.symm ab))
  have ca := f.front _ _ f.root ma (g.outer _ _ nc na (G.symm ac))
  have nb := keep _ g.root
  have tc := stay _ f.root
  have ne : b ≠ c := fun h => nc (h ▸ g.root)
  have ax : a ≠ x := by rintro rfl; exact G.irr _ xa
  have ay : a ≠ y := by rintro rfl; exact G.irr _ ya
  exact three_paths_forbidden (fun J m => pl J (g.minor.trans (f.minor.trans m)))
    (f.outer _ _ mx my (g.outer _ _ nx ny xy)) (f.outer _ _ mx ma (g.outer _ _ nx na xa))
    (I.symm bx) (I.symm cx) (f.outer _ _ my ma (g.outer _ _ ny na ya))
    (I.symm by') (I.symm cy) nb.2.2.symm tc.2.2.symm ne
    (.step (.start ⟨ax,ay,tc.2.2.symm⟩) (.inr ba) ⟨nb.1,nb.2.1,ne⟩)
    (reverse_walk (from_fold (reverse_walk r') f mb))
    (.step (.start ⟨ax,ay,nb.2.2.symm⟩) (.inr ca) ⟨tc.1,tc.2.1,ne.symm⟩)

end Xinghan.Joint.Ordered
