import RimProbeFiveBase

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}
variable {w₀ : Fin 10 → V}
variable {p : Fin 5 → V}
variable {q r : Fin 5 → V} {s t l₀ : Fin 5}

structure ExtraAt (R : V → V → Prop) (x : V) (p q : Fin 5 → V) (i : Fin 5) (v : V) : Prop where
  adj : R (p i) v
  off : v ∉ petalSet x p
  left : v ≠ q i
  right : v ≠ q (i+1)

lemma ExtraAt.fresh (t : ExtraAt R x p q s v) : v ∉ fiveBase x p q s := by
  intro n
  rcases base_mem.mp n with e|e|e|e|e
  · exact t.left e
  · exact t.right e
  · exact t.off (petal_mem.mpr (.inl e))
  · exact t.off (petal_mem.mpr (.inr ⟨_,e.symm⟩))
  · exact t.off (petal_mem.mpr (.inr ⟨_,e.symm⟩))

variable [Fintype V]

theorem extra_point (h : FullFan R x p) (z : MaximalNet R S)
    (g : ∀ i, JointAt p R x i (q i)) (m : 5 < (friends R S (p s)).card) :
    ∃ v, ExtraAt R x p q s v := by
  have d := base_card h z g s
  obtain ⟨v,t,n⟩ := Finset.exists_mem_notMem_of_card_lt_card (d.trans_lt m)
  have e := (friend_mem.mp t).2
  have b := mt base_mem.mpr n
  obtain ⟨l,k⟩ := not_or.mp b
  obtain ⟨r,y⟩ := not_or.mp k
  refine ⟨v,e,?_,l,r⟩
  intro f
  exact y ((petal_mem.mp f).imp_right (fun t =>
    h.close_by z.toCriticalNet ((h.center_iff _).mpr t) e))

theorem six_exact (h : FullFan R x p) (z : MaximalNet R S)
    (g : ∀ i, JointAt p R x i (q i)) (m : (friends R S (p s)).card = 6)
    (a : ExtraAt R x p q s v) :
    friends R S (p s) = insert v (fiveBase x p q s) := by
  have sub := Finset.insert_subset (friend_mem.mpr ⟨(z.names _ _ a.adj).2,a.adj⟩)
    (base_in h z.toCriticalNet g s)
  symm
  apply Finset.eq_of_subset_of_card_le sub
  rw [m,Finset.card_insert_of_notMem a.fresh,base_card h z g s]

lemma ExtraAt.only (a : ExtraAt R x p q s v) (h : FullFan R x p) (z : MaximalNet R S)
    (g : ∀ i, JointAt p R x i (q i)) (e : R (p t) v) : s = t := by
  by_contra n
  exact (h.pair_joint z g a.off a.adj e n).elim a.left a.right

lemma ExtraAt.ne_joint (a : ExtraAt R x p q s v) (h : FullFan R x p) (z : MaximalNet R S)
    (g : ∀ i, JointAt p R x i (q i)) (t : Fin 5) : v ≠ q t := by
  intro n
  have b := a.only h z g (n.symm ▸ (g t).1.2 : R (p t) v)
  have c := a.only h z g (n.symm ▸ (g t).1.1 : R (p (t-1)) v)
  exact (show ∀ t : Fin 5, t ≠ t-1 by decide) t (b.symm.trans c)

end Frontier

end Xinghan.Plane
