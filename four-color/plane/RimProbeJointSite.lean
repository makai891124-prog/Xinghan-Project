import RimProbeFiveLinks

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

lemma JointAt.fixed (h : FullFan R x p) (z : CriticalNet R S)
    (a : JointAt p R x s v) (b : JointAt p R x s w) : w = v :=
  (resolve_mutual z (h.prev_five s)
    ⟨z.simple.back _ _ (h.spoke _),z.simple.back _ _ (h.spoke _)⟩ a.1 a.2.symm b.1).resolve_left b.2

variable [Fintype V]

lemma JointAt.ends (h : FullFan R x p) (z : MaximalNet R S)
    (a : JointAt p R x s v) (e : R (p t) v) : t = s-1 ∨ t = s := by
  by_contra n
  obtain ⟨u,w⟩ := not_or.mp n
  have r := z.no_empty_square a.2.symm (a.notInner h z.toCriticalNet)
    (h.spoke t) (h.spoke (s-1)) e a.1.1 (h.inj.ne u)
  have b := z.no_empty_square a.2.symm (a.notInner h z.toCriticalNet)
    (h.spoke t) (h.spoke s) e a.1.2 (h.inj.ne w)
  exact no_mutual_edge z.toCriticalNet (h.spoke t)
    ⟨h.spoke _,r⟩ ⟨h.spoke _,b⟩ (h.prev_five s)

theorem joint_unique (h : FullFan R x p) (z : MaximalNet R S)
    (g : ∀ i, JointAt p R x i (q i)) : Injective q := by
  intro i j t
  have r := (g j).ends h z (t ▸ (g i).1.2 : R (p i) (q j))
  have a := (g j).ends h z (t ▸ (g i).1.1 : R (p (i-1)) (q j))
  exact (show ∀ i j : Fin 5, (i = j-1 ∨ i = j) →
      (i-1 = j-1 ∨ i-1 = j) → i = j by decide) i j r a

lemma FullFan.pair_joint (h : FullFan R x p) (z : MaximalNet R S) (g : ∀ i, JointAt p R x i (q i))
    (off : v ∉ petalSet x p) (a : R (p s) v) (b : R (p t) v) (ne : s ≠ t) :
    v = q s ∨ v = q (s+1) := by
  obtain ⟨u,w⟩ := not_or.mp (mt petal_mem.mpr off)
  have r := z.no_empty_square (Ne.symm u) (mt (h.center_iff v).mp w)
    (h.spoke s) (h.spoke t) a b (h.inj.ne ne)
  rcases h.close_by z.toCriticalNet (h.spoke t) r with k|k
  · exact .inl ((g s).fixed h z.toCriticalNet ⟨⟨k ▸ b,a⟩,u⟩)
  right
  apply (g (s+1)).fixed h z.toCriticalNet
  rw [JointAt,(show ∀ i : Fin 5, i+1-1 = i by decide) s]
  exact ⟨⟨a,k ▸ b⟩,u⟩

end Frontier

end Xinghan.Plane
