import RimProbeGapTwo

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}

open Relation
variable {F H : ℕ → V → Hue} {i j : ℕ} {u : ℕ × V}

variable [Fintype V]

lemma passesEdge.cut_size (w : passesEdge R x B (fromTick B 10) n)
    (z : MaximalNet R S) (b : dialRun (holes R x) p y x β B) :
    2 ≤ (recolouredSet S x (B n) (B (n+10))).card := by
  obtain ⟨a,c,d,e,w,u⟩ := w
  have v : R a c := w.elim id (z.simple.back _ _)
  have t : omitAt R x a c := ⟨d,e,v⟩
  unfold fromTick at u
  rw [show 10+n=n+10 by omega] at u
  have m := rim_rows.mp (orbit_mem.mp (b n).1).1 t
  have l := rim_rows.mp (orbit_mem.mp (b (n+10)).1).1 t
  obtain ⟨j₁,j₂⟩ := z.names _ _ v
  exact Finset.one_lt_card.mpr ⟨a,recolouredSet.mem.mpr ⟨d,j₁,fun k => m (k.trans u)⟩,
    c,recolouredSet.mem.mpr ⟨e,j₂,fun k => l (u.trans k)⟩,z.simple.diff _ _ v⟩

theorem FullFan.sixty_four
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ)
    (g : ∀ t a, a ≠ x → B (t+20) a = B t a) :
    64 ≤ ∑ j : Fin 10, (driftEdges R S x (B (n+j.val)) (B (n+j.val+10))).card := by
  obtain ⟨i,j,e,r,t⟩ := h.two_passes z b n g
  have w : (64:ℕ) = ∑ a : Fin 10, (6 + (if a=i then 2 else 0) + if a=j then 2 else 0) := by
    simp [Finset.sum_add_distrib]
  rw [w]
  apply Finset.sum_le_sum
  intro a _
  by_cases y : a=i
  · subst a
    simpa [e] using h.drift_eight z k b (n+i.val) (r.cut_size z b)
  by_cases d : a=j
  · subst a
    simpa [e.symm] using h.drift_eight z k b (n+j.val) (t.cut_size z b)
  simpa [y,d] using h.drift_six z k b (n+a.val)

theorem FullFan.small_cut_sum
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ)
    (d : viewMass (holes R x) p (afterJoint q) β = 8) :
    64 ≤ ∑ j : Fin 10, (driftEdges R S x (B (n+j.val)) (B (n+j.val+10))).card :=
  h.sixty_four z k b n (h.twenty z k d b)
end Frontier

end Xinghan.Plane
