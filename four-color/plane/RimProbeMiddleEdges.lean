import RimProbeMiddle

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

variable [Fintype V]

lemma ExtraAt.same (a : ExtraAt R x p q s v) (h : FullFan R x p) (z : MaximalNet R S)
    (g : ∀ i, JointAt p R x i (q i)) (m : (friends R S (p s)).card = 6)
    (e : bothNear R (p s) v w) : w = q s ∨ w = q (s+1) := by
  have y : w ∈ friends R S (p s) := friend_mem.mpr ⟨(z.names _ _ e.1).2,e.1⟩
  rw [six_exact h z g m a,Finset.mem_insert,base_mem] at y
  have n : ∀ i, s ≠ i → R v (p i) → False :=
    fun i d r => d (a.only h z g (z.simple.back _ _ r))
  rcases y with rfl|d|d|rfl|rfl|rfl
  · exact (z.simple.diff _ _ e.2 rfl).elim
  · exact .inl d
  · exact .inr d
  · exact (a.off (petal_mem.mpr (.inr ((h.center_iff _).mp (z.simple.back _ _ e.2))))).elim
  · exact (n _ ((show ∀ i : Fin 5, i ≠ i-1 by decide) s) e.2).elim
  exact (n _ ((show ∀ i : Fin 5, i ≠ i+1 by decide) s) e.2).elim

theorem ExtraAt.sides (a : ExtraAt R x p q s v) (h : FullFan R x p) (z : MaximalNet R S)
    (g : ∀ i, JointAt p R x i (q i)) (m : (friends R S (p s)).card = 6) :
    R (q s) v ∧ R v (q (s+1)) := by
  obtain ⟨b,t,d⟩ := z.other a.adj (q (s+1))
  obtain ⟨c,u,f⟩ := z.other a.adj (q s)
  obtain rfl := (a.same h z g m t).resolve_right d
  obtain rfl := (a.same h z g m u).resolve_left f
  exact ⟨z.simple.back _ _ t.2,u.2⟩

lemma extra_inj (h : FullFan R x p) (z : MaximalNet R S)
    (g : ∀ i, JointAt p R x i (q i)) (e : ∀ i, ExtraAt R x p q i (r i)) :
    Injective r := by
  intro i j k
  exact (e i).only h z g (k.symm ▸ (e j).adj : R (p j) (r i))

end Frontier

end Xinghan.Plane
