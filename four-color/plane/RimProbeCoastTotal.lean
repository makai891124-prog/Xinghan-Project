import RimProbeCoastSignal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}

variable [Fintype V]

lemma FullFan.any_move (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ) :
    (recolouredSet S x (B n) (B (n+10))).Nonempty := by
  obtain ⟨v,e,h⟩ := h.change_on_net z b n
  exact ⟨v,Finset.mem_filter.mpr ⟨e,fun t => h (by rw [t];exact ⟨Iff.rfl,Iff.rfl⟩)⟩⟩

theorem FullFan.drift_eight
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ)
    (m : 2 ≤ (recolouredSet S x (B n) (B (n+10))).card) :
    8 ≤ (driftEdges R S x (B n) (B (n+10))).card := by
  unfold driftEdges
  rw [shorePairs.count]
  refine h.eight_out z (Finset.filter_subset _ _) m ?_ (z.names _ _ (k 0).1.2).2 ?_
    (k 0).2 ((k 0).notInner h z.toCriticalNet)
  · exact fun i r => (recolouredSet.mem.mp r).2.2 (b.ten_rim i n).1
  exact fun r => (recolouredSet.mem.mp r).2.2 (b.ten_rim 0 n).2

theorem FullFan.drift_six
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (b : dialRun (holes R x) p (afterJoint q) x β B) (n : ℕ) :
    6 ≤ (driftEdges R S x (B n) (B (n+10))).card := by
  by_cases m : 2 ≤ (recolouredSet S x (B n) (B (n+10))).card
  · exact le_trans (by decide) (h.drift_eight z k b n m)
  obtain ⟨a,r⟩ := h.any_move z b n
  have l := recolouredSet.sole z r (by omega) (h.inside_move b r)
    (rim_rows.mp (orbit_mem.mp (b n).1).1) (rim_rows.mp (orbit_mem.mp (b (n+10)).1).1)
  unfold driftEdges
  rw [shorePairs.count]
  exact l.trans (landing.sole z.toCriticalNet r (by omega))
end Frontier

end Xinghan.Plane
