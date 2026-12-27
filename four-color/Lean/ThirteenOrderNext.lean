import ThirteenOrderFollow

/-! 一对已配好，下一对若能绕开整块连通，两点的配对就确定了。 -/

namespace Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

def reach (G : Graph V) (A : V → Prop) (a : V) := Walk G.edge A a

theorem next_pair {a' : V} (pl : Planar G) (xy : G.edge x y)
    (xa : G.edge x a) (ya : G.edge y a')
    (xb : G.edge x b) (yc : G.edge y c) (yd : G.edge y d) (xe : G.edge x e)
    (ab : G.edge a b) (ac : G.edge a' c)
    (m : Walk G.edge K a a') (p : Walk G.edge A b d) (q : Walk G.edge A c e)
    (away : ∀ i, K i → i ≠ x ∧ i ≠ y) (safe : ∀ i, A i → i ≠ x ∧ i ≠ y)
    (split : ∀ i, K i → ¬A i)
    (r : Walk G.edge (fun i => i ≠ x ∧ i ≠ y ∧ ¬reach G K a i) b c) :
    Walk G.edge A b c := by
  apply Classical.byContradiction
  intro no
  have pm : Walk G.edge (reach G K a) a a' := Fixed.stay_inside m (fun _ t => t)
  obtain ⟨H,S,g,ha,sub⟩ := fold_walk pm
  have nx : ¬ S x := fun h => (away _ (sub _ h).ends).1 rfl
  have ny : ¬ S y := fun h => (away _ (sub _ h).ends).2 rfl
  have miss := fun i t h => split i (sub i h).ends t
  have b₀ := (reverse_walk p).ends
  have c₀ := (reverse_walk q).ends
  have path := outside_walk r g (fun i h t => h.2.2 (sub i t))
  have old : Walk H.edge (avoid3 x y a) b c := by
    refine Fixed.stay_inside path ?_
    intro i h
    obtain ⟨hx,hy,ne⟩ := h.ends
    exact ⟨hx,hy,by rintro rfl; exact ne (sub _ g.root)⟩
  have bound (i : V) (t : A i) : avoid3 x y a i :=
    ⟨(safe i t).1,(safe i t).2,by rintro rfl; exact miss _ t g.root⟩
  have more {l j} (w : Walk G.edge A l j) : Walk H.edge (reach G A l) l j :=
    outside_walk (Fixed.stay_inside w (fun _ h => h)) g (fun i h => miss i h.ends)
  exact two_followers (fun J j => pl J (g.minor.trans j)) (g.outer _ _ nx ny xy)
    (H.symm (g.front _ _ g.root nx (G.symm xa))) (H.symm (g.front _ _ ha ny (G.symm ya)))
    (g.outer _ _ nx (miss b b₀) xb) (g.outer _ _ ny (miss c c₀) yc)
    (g.outer _ _ ny (miss _ p.ends) yd) (g.outer _ _ nx (miss _ q.ends) xe)
    (g.front _ _ g.root (miss b b₀) ab) (g.front _ _ ha (miss c c₀) ac)
    (more p) (more q) (fun i h => bound i h.ends) (fun i h => bound i h.ends)
    (fun _ h k => no (h.append (reverse_walk k))) old

end Xinghan.Joint.Ordered
