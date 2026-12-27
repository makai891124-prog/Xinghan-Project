import ThirteenStreamSame

/-! 删去一整个配对分量后，同一外部连通块内至多有一个同侧的下一点。 -/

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

def beyond (G : Graph V) (K : V → Prop) (x y a i : V) :=
  i ≠ x ∧ i ≠ y ∧ ¬reach G K a i

theorem alone (m : Bands G x y F L R) (h : L i a) (k : L (!i) b) (t : L (!i) c)
    (ab : G.edge a b) (ac : G.edge a c)
    (r : Walk G.edge (beyond G (F i) x y a) b c) : b = c := by
  apply Classical.byContradiction
  intro no
  obtain ⟨a',ra,path,_⟩ := (m.row i).toRight _ h
  obtain ⟨d,rd,p,_⟩ := (m.row (!i)).toRight _ k
  obtain ⟨e,re,q,_⟩ := (m.row (!i)).toRight _ t
  have prev : Walk G.edge (reach G (F i) a) a a' := Fixed.stay_inside path fun _ w => w
  obtain ⟨H,S,g,ha,sub⟩ := fold_walk prev
  have nx : ¬S x := fun h => (m.away _ _ (sub _ h).ends).1 rfl
  have ny : ¬S y := fun h => (m.away _ _ (sub _ h).ends).2 rfl
  have miss := fun j w l => m.split _ _ (sub j l).ends w
  have nb := miss b (m.inside k)
  have nc := miss c (m.inside t)
  have old : Walk H.edge (avoid3 x y a) b c := by
    apply Fixed.stay_inside (outside_walk r g fun j w l => w.2.2 (sub j l))
    intro j w
    exact ⟨w.ends.1,w.ends.2.1,by rintro rfl; exact w.ends.2.2 (sub _ g.root)⟩
  have bound (j : V) (u : F (!i) j) : avoid3 x y a j :=
    ⟨(m.away _ _ u).1,(m.away _ _ u).2,by rintro rfl; exact miss _ u g.root⟩
  have more {u v} (w : Walk G.edge (F (!i)) u v) :
      Walk H.edge (reach G (F (!i)) u) u v :=
    outside_walk (Fixed.stay_inside w fun _ h => h) g fun j l => miss j l.ends
  exact same_two (planarMinor m.pl g.minor) (g.outer _ _ nx ny m.xy)
    (H.symm (g.front _ _ g.root nx (G.symm (m.left _ _ h))))
    (H.symm (g.front _ _ ha ny (G.symm (m.right _ _ ra))))
    (g.outer _ _ nx nb (m.left _ _ k)) (g.outer _ _ nx nc (m.left _ _ t))
    (g.outer _ _ ny (miss _ p.ends) (m.right _ _ rd))
    (g.outer _ _ ny (miss _ q.ends) (m.right _ _ re))
    (g.front _ _ g.root nb ab) (g.front _ _ g.root nc ac)
    (more p) (more q) (fun _ w => bound _ w.ends) (fun _ w => bound _ w.ends)
    (fun _ w l => (m.row (!i)).disjoint k t no w l) old

end Xinghan.Joint.Stream
