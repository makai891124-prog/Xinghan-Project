import RimProbeTriangleZero

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {u : Fin 7 → V} {T : Tables V} {E : Finset (V × V)}

variable {f : V → Hue}

lemma seven_pos {w : Seven} :
    0 < weightAt u T w ↔ ∃ g ∈ T, g ∘ u = w := by
  unfold weightAt
  rw [Int.natCast_pos,Finset.card_pos]
  simp only [Finset.Nonempty,Finset.mem_filter]

variable [Fintype V]

theorem TriangleDisk.no_lace (h : TriangleDisk E u T) (m : f ∈ T)
    (a : f (u 0) = q1) (b : f (u 4) = q0)
    (c : f (u 5) = q1) (d : f (u 6) = q0)
    (e : f (u 2) ≠ q2) (g : f (u 2) ≠ q3)
    (i : f (u 1) ≠ q2) (j : f (u 3) ≠ q3)
    (l : f (u 1) ≠ f (u 2)) (k : f (u 2) ≠ f (u 3))
    (p : f (u 1) ≠ f (u 0)) (r : f (u 3) ≠ f (u 4)) : False := by
  have q := h.shut _ m
  simp only [triangleRoom,comp_apply,a,b,c,d] at q
  rw [a] at p
  rw [b] at r
  have v : f (u 2) = q0 ∨ f (u 2) = q1 := by
    rcases palette_exhaust (f (u 2)) with t|t|t|t
    · exact .inl t
    · exact .inr t
    · exact (e t).elim
    exact (g t).elim
  rcases v with t|t
  · have s : f (u 3) = q1 := by
      by_contra no
      exact q q2 q1 q3 ⟨by decide,by decide,by decide,by decide,i.symm,e.symm,
        by rw [t];decide,Ne.symm no,by decide,by decide,by decide,by decide,by decide⟩
    have y : f (u 1) = q3 := by
      rw [t] at l
      exact (((palette_exhaust (f (u 1))).resolve_left l).resolve_left p).resolve_left i
    have z : 0 < weightAt u T (seven q1 q3 q0 q1 q0 q1 q0) :=
      seven_pos.mpr ⟨f,m,seven_ext a y t s b c d⟩
    rw [h.relabel (s:=seven q0 q1 q2 q0 q2 q0 q2)
      (perm6 q2 q0 q3 q1 (palette q1 q3 q0 q2) ⟨rfl,rfl,rfl,rfl⟩)
      (seven_ext rfl rfl rfl rfl rfl rfl rfl),h.excluded.2] at z
    exact lt_irrefl _ z
  have s : f (u 1) = q0 := by
    by_contra no
    exact q q0 q3 q2 ⟨by decide,by decide,by decide,by decide,Ne.symm no,
      by rw [t];decide,g.symm,j.symm,by decide,by decide,by decide,by decide,by decide⟩
  have y : f (u 3) = q2 := by
    rw [t] at k
    exact (((palette_exhaust (f (u 3))).resolve_left r).resolve_left k.symm).resolve_right j
  have z : 0 < weightAt u T (seven q1 q0 q1 q2 q0 q1 q0) :=
    seven_pos.mpr ⟨f,m,seven_ext a s t y b c d⟩
  rw [h.relabel (s:=seven q0 q1 q0 q2 q1 q0 q1)
    (perm6 q1 q0 q2 q3 (palette q1 q0 q2 q3) ⟨rfl,rfl,rfl,rfl⟩)
    (seven_ext rfl rfl rfl rfl rfl rfl rfl),h.excluded.1] at z
  exact lt_irrefl _ z

end Frontier

end Xinghan.Plane
