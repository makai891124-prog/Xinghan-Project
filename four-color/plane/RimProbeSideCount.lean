import RimProbeSidePatterns

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}


variable {s r : Fin 6} {t : Six}
variable {R L : V → V → Prop} {x v w y : V} {S K : Finset V} {f : V → Hue}

theorem FullFan.side_iff (h : FullFan R x u) (z : CriticalNet R S) :
    flank (asGraph z.simple) x (u 1) (u 0) (u 2) f ↔ sideAtOne (f ∘ u) := by
  constructor
  · rintro ⟨m,q⟩
    have k (i : Fin 6) (e : i ≠ 1) : f (u i) ≠ f (u 1) :=
      fun d => e (h.inj (m _ (h.spoke i) d))
    exact ⟨q,k _ (by decide),k _ (by decide),k _ (by decide),k _ (by decide)⟩
  rintro ⟨m,a,b,c,d⟩
  simp only [comp_apply] at m a b c d
  refine ⟨?_,m⟩
  intro v e k
  obtain ⟨i,rfl⟩ := h.full _ e
  match i with
  | 0 => exact (a k).elim
  | 1 => rfl
  | 2 => exact (a (m.trans k)).elim
  | 3 => exact (b k).elim
  | 4 => exact (c k).elim
  | 5 => exact (d k).elim

variable [Fintype V]

lemma every_hole (z : CriticalNet R S) (x : V) :
    everyRecord (asGraph z.simple) x = holes R x := by
  ext f
  simp only [everyRecord,Finset.mem_filter,Finset.mem_univ,true_and,holes,rim_rows]
  exact ⟨fun h _ _ p => h _ _ ⟨p.2.2,p.1,p.2.1⟩,
    fun h _ _ p => h ⟨p.2.1,p.2.2,p.1⟩⟩

theorem FullFan.side_count (h : FullFan R x u) (z : CriticalNet R S) :
    (edgeWeight (asGraph z.simple) x (u 1) (u 0) (u 2) : ℤ) =
      24 * (weightAt u (holes R x) evenThree + weightAt u (holes R x) innerPair) := by
  have a := h.six_holes z
  rw [edge_rows,every_hole z,← Finset.sum_boole,mul_add,← a.unlabelled,← a.unlabelled,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f m
  rw [h.side_iff z]
  exact count_side (a.full _ m) (a.around _ m)

end Frontier

end Xinghan.Plane
