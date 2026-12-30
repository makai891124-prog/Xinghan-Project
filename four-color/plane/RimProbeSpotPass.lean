import RimProbeSpotSix

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable [Fintype V]

lemma FullFan.spot_only (h : FullFan R x p) (z : CriticalNet R S)
    (r : f ∈ twoTags (holes R x) (p 1) (p 3) a b) :
    soleAt (asGraph z.simple) x (p 2) f := by
  obtain ⟨e,l⟩ := Finset.mem_filter.mp r
  have m := (Finset.mem_filter.mp e).1
  have d : pentExit (omitAt R x) p = 0 :=
    le_antisymm (le_of_not_gt (mt (h.exit_total z.simple).mpr z.failure))
      (Finset.sum_nonneg (fun i _ => pair_bound _ _ i))
  obtain ⟨σ,q⟩ := (name_five_iff (((h.as_cap z).sealed d).full f m)).mpr l
  intro v c t
  obtain ⟨i,rfl⟩ := h.full _ c
  have k : (f ∘ p) i = (f ∘ p) 2 := t
  rw [q,comp_apply,comp_apply] at k
  exact congrArg p ((by decide : ∀ i, lockB i = lockB 2 → i = 2) i (σ.injective k))

def avoids (x w v : V) := v ≠ x ∧ v ≠ w

lemma tags_pass (z : CriticalNet R S) (e : R x w)
    (d : avoids x w a) (g : avoids x w b) (j : avoids x w v) (k : avoids x w n)
    (u : ∀ f ∈ twoTags (holes R x) a b v n, soleAt (asGraph z.simple) x w f) :
    (twoTags (holes R x) a b v n).card ≤ (twoTags (holes R w) a b v n).card := by
  apply Finset.card_le_card_of_injOn (passBlank x w)
  · intro f s
    obtain ⟨m,l⟩ := Finset.mem_filter.mp s
    obtain ⟨t,r⟩ := Finset.mem_filter.mp m
    have y : f ∈ everyRecord (asGraph z.simple) x := by rwa [every_hole z]
    have a₀ := (pass_good e ((whole_stable _ _).valid _ y) (u f s)).1
    have c : passBlank x w f ∈ holes R w := by
      rw [← every_hole z]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,a₀⟩
    have fix (i) (q : avoids x w i) : passBlank x w f i = f i :=
      congrArg f (Equiv.swap_apply_of_ne_of_ne q.1 q.2)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨c,by rwa [fix _ j,fix _ k]⟩,
      by rwa [fix _ d,fix _ g]⟩
  intro f _ g _ same
  exact (reverse_blank _ _ _).symm.trans
    ((congrArg (passBlank w x) same).trans (reverse_blank _ _ _))

end Frontier

end Xinghan.Plane
