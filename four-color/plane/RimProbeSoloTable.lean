import RimProbeSixSingles

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {I V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}
variable {s r : Fin 6} {t : Six} {c : Hue}
variable {R : V → V → Prop} {x : V} {S : Finset V} {f : V → Hue}

def soloAt (u : Fin 6 → V) (T : Tables V) (s : Fin 6) :=
  ∑ f ∈ T, if alone (f ∘ u) s then (1:ℤ) else 0

theorem Saturated.solo_total (h : Saturated E u T) :
    (∑ s, soloAt u T s) = 2 * (T.card : ℤ) + 24 * tripleMass u T := by
  rw [tripleMass,mul_add,← h.unlabelled,← h.unlabelled,
    show 2 * (T.card:ℤ) = ∑ _ ∈ T, (2:ℤ) by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm],← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  unfold soloAt
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f m => six_alone_total (h.around _ m) (h.full _ m)

lemma FullFan.rim_sole (h : FullFan R x u) (z : CriticalNet R S) (s : Fin 6) :
    alone (f ∘ u) s ↔ soleAt (asGraph z.simple) x (u s) f := by
  constructor
  · intro e y m a
    obtain ⟨i,rfl⟩ := h.full _ m
    exact congrArg u (e i a)
  intro k j e
  exact h.inj (k _ (h.spoke j) e)

theorem FullFan.solo_count [Fintype V] (h : FullFan R x u) (z : CriticalNet R S) (s : Fin 6) :
    soloAt u (holes R x) s = 72 * radial u (holes R x) s := by
  have e := triple_count z (h.six_shared z s)
    (h.inj.ne ((show ∀ i : Fin 6, i-1 ≠ i+1 by decide) s))
  have a : soloAt u (holes R x) s =
      ((singleRows (asGraph z.simple) x (u s)).card:ℤ) := by
    rw [soloAt,singleRows,every_hole z,← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro f _
    simp only [h.rim_sole z s]
  have m := h.radial_count z s
  omega

end Frontier

end Xinghan.Plane
