import RimProbeDartOdd

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R Q : V → V → Prop} {x i j : D}
variable {n : G.node (G.node x) ≠ x} {r s : D ⊕ Bool}
variable {S U : Finset V} {a b c d : V}

variable {W : V → V → ℤ} {o : V} {p : Fin 5 → V}

theorem FullFan.odd_line (u : FullFan R o p) (z : MaximalNet R S)
    (w : ∀ a b, W a b = - W b a)
    (t : ∀ a b c, omitAt R o a b → omitAt R o b c → omitAt R o c a →
      faceLine W a b c = 0)
    (r : ∀ i, W (p i) (p (i+1)) = 2 ∨ W (p i) (p (i+1)) = -2)
    (v : ∀ y, W o y = 0) : False := by
  obtain ⟨D,ft,G,k,h,m⟩ := cheapest z.drawn
  let A := Finset.univ.filter (fun i => k i = o)
  have c : A.card = 5 := (label_count z.toCriticalNet h m o).trans (u.card z.toCriticalNet)
  let F := fun i => faceLine W (k i) (k (G.node i)) (k (G.edge i))
  have e : (∑ i ∈ A, F i) = 0 := by
    unfold A
    rw [Finset.sum_filter]
    exact z.cancel_outside h m w t
  apply five_mod_four A c F _ e
  intro i a
  have q := (Finset.mem_filter.mp a).2
  have b := all_live z.simple h m i
  have d := all_live z.simple h m (G.node i)
  rw [return_label h,q] at d
  rw [q] at b
  have l := z.corner h m i
  unfold F faceLine
  rw [q,v,w (k (G.edge i)) o,v,neg_zero,add_zero,zero_add]
  obtain ⟨s,y⟩ := u.full _ (z.simple.back _ _ d)
  rw [← y] at l ⊢
  rcases u.close_by z.toCriticalNet b (z.simple.back _ _ l) with g|g
  · have p := r (s-1)
    rw [sub_add_cancel] at p
    rw [g,w]
    omega
  rw [g]
  exact r _

end Frontier

end Xinghan.Plane
