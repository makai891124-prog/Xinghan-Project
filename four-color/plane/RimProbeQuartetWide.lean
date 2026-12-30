import RimProbeQuartetSpace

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

theorem FullFan.drift_wide
 (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ) :
    ∃ i : Fin 10, 2 ≤ (recolouredSet S x (B (n+i.val)) (B (n+i.val+10))).card ∧
      ∃ a c, omitAt R x a c ∧ B (n+i.val+10) a = B (n+i.val) c := by
  obtain ⟨i,j,a,c,d,e,w,u⟩ := h.passes z b n
  have v : R a c := w.elim id (z.simple.back _ _)
  have t : omitAt R x a c := ⟨d,e,v⟩
  unfold fromTick at u
  rw [show 10+(n+i)=n+i+10 by omega] at u
  have m := rim_rows.mp (orbit_mem.mp (b (n+i)).1).1 t
  have l := rim_rows.mp (orbit_mem.mp (b (n+i+10)).1).1 t
  obtain ⟨j₁,j₂⟩ := z.names _ _ v
  refine ⟨⟨i,j⟩,?_,a,c,t,u⟩
  exact Finset.one_lt_card.mpr ⟨a,recolouredSet.mem.mpr ⟨d,j₁,fun k => m (k.trans u)⟩,
    c,recolouredSet.mem.mpr ⟨e,j₂,fun k => l (u.trans k)⟩,z.simple.diff _ _ v⟩
end Frontier

end Xinghan.Plane
