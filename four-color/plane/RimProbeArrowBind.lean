import RimProbeArrowBoard

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Relation Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b : V} {p q y : Fin 5 → V} {S : Finset V}
variable {F H B : ℕ → V → Hue} {n : ℕ} {β : Fin 5 → Bool}
variable {A : Time → V → Bool → Hue}

lemma splitArrows.loop (k : gridLock p A) (u : splitArrows (onGrid R x A) flipLit) :
    ∃ W : Time → V → Hue,
      (∀ t a b, omitAt R x a b → W t a ≠ W t b) ∧
      (∀ t, W t ∘ ringShift p (tickAt t) = lockB) ∧
      (∀ t, pulse (W t) (W (t+1)) x) := by
  obtain ⟨z,e⟩ := u.grid
  refine ⟨fun t a => A t a (z t a),?_,?_,?_⟩
  · exact fun t a b h l => e t a t b (.inl ⟨rfl,h,l⟩)
  · exact fun t => funext (fun i => k t i _)
  intro t v i
  exact Classical.byContradiction (fun j => e t v (t+1) v (.inr ⟨rfl,rfl,i,j⟩))

variable [Fintype V]

theorem DiskSum.grid_bind (d : DiskSum R x p) (k : gridLock p A) :
    doubleBind (onGrid R x A) flipLit := by
  by_contra r
  obtain ⟨_,a,b,c⟩ := ((mirror_grid R x A).split_iff.mpr r).loop k
  exact d.no_ten_loop a b c

theorem FullFan.grid_bind (h : FullFan R x p) (z : MaximalNet R S) (k : gridLock p A) :
    doubleBind (onGrid R x A) flipLit := by
  by_contra r
  obtain ⟨W,a,b,c⟩ := ((mirror_grid R x A).split_iff.mpr r).loop k
  exact h.no_ten_loop z (A:=W) (fun t => rim_rows.mpr (fun _ _ e => a t _ _ e)) b c
end Frontier

end Xinghan.Plane
