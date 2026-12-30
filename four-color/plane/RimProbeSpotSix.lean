import RimProbeSpotWeight

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

lemma nest_two_names {t : Six} (d : Surjective t) :
    matchesByName t nestCode ↔ t 1 = t 5 ∧ t 2 = t 4 := by
  constructor
  · rintro ⟨σ,rfl⟩
    exact ⟨rfl,rfl⟩
  rintro ⟨u,v⟩
  exact saturates_names d (palette (t 0) (t 1) (t 2) (t 3)) _
    (six_ext rfl rfl rfl rfl v u)

theorem Saturated.tag_nest (h : Saturated E u T) :
    ((twoTags T (u 1) (u 5) (u 2) (u 4)).card : ℤ) =
      24 * weightAt u T nestCode := by
  rw [← h.unlabelled,twoTags,Finset.filter_filter,← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro f m
  have e : matchesByName (f ∘ u) nestCode ↔ f (u 2) = f (u 4) ∧ f (u 1) = f (u 5) :=
    (nest_two_names (h.full _ m)).trans and_comm
  simp only [e]

variable [Fintype V]

lemma FullFan.nest_only (h : FullFan R x u) (z : CriticalNet R S)
    (r : f ∈ twoTags (holes R x) (u 1) (u 5) (u 2) (u 4)) :
    soleAt (asGraph z.simple) x (u 0) f := by
  obtain ⟨e,b⟩ := Finset.mem_filter.mp r
  obtain ⟨m,c⟩ := Finset.mem_filter.mp e
  obtain ⟨σ,q⟩ := (nest_two_names ((h.six_holes z).full f m)).mpr ⟨b,c⟩
  intro v d t
  obtain ⟨i,rfl⟩ := h.full _ d
  have k : (f ∘ u) i = (f ∘ u) 0 := t
  rw [← q,comp_apply,comp_apply] at k
  exact congrArg u ((by decide : ∀ i, nestCode i = nestCode 0 → i = 0) i (σ.injective k))

end Frontier

end Xinghan.Plane
