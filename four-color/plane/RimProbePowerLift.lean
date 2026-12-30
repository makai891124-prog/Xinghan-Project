import RimProbePowerOutside

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Canopy
variable {n : ℕ} {a b c : Hue} {u : List Hue} {P S : List Hue → Prop}
variable {V : Type} {R : V → V → Prop} {x : V} {p : Fin 5 → V}
variable {f : V → Hue} {K : Finset V} {w : Fin 5 → Hue} {s : Fin 5}

def pinLift (R : V → V → Prop) (p : Fin 5 → V) (g : V → PinSpace) :=
  (∀ ⦃a b⦄, R a b → allApart (g a) (g b)) ∧ g ∘ p = powerPin ringTags

theorem pinLift.replicate {g : V → PinSpace} (e : pinLift R p g)
    (u : goodWord w) (v : Surjective w) : hasWord R p w := by
  obtain ⟨f,c,d⟩ := (ringTags.exact w).mpr ⟨u,v⟩
  refine ⟨f ∘ g,fun _ _ a => c (e.1 a),?_⟩
  rw [comp_assoc,e.2,d]

theorem pinLift.iff :
    (∃ g, pinLift R p g) ↔ ∀ w, goodWord w → Surjective w → hasWord R p w := by
  constructor
  · rintro ⟨g,e⟩ w
    exact e.replicate
  intro v
  exact (power_map_iff R p ringTags).mp (fun i => v _ (ringTags.good i) (ringTags.hit i))

variable [Fintype V]

theorem FullFan.to_power (h : FullFan R x p) (z : CriticalNet R K) :
    ∃ g, pinLift (omitAt R x) p g := by
  apply (power_map_iff _ _ ringTags).mp
  intro i
  have t := h.first_positive z
  rw [← h.one_number z i 0] at t
  obtain ⟨f,w,a⟩ := pentCount.pos.mp t
  refine ⟨f,w,funext fun j => ?_⟩
  have b := congrFun a (j-i)
  simpa only [comp_apply,ringShift,show i+(j-i) = j by abel,ringTags,lockB] using b

theorem FullFan.simulation (h : FullFan R x p) (z : CriticalNet R K) (w : Fin 5 → Hue) :
    hasWord (omitAt R x) p w ↔ hasWord allApart (powerPin ringTags) w := by
  rw [ringTags.exact]
  constructor
  · rintro ⟨f,t,rfl⟩
    exact ⟨(h.omission z.simple).good t,h.rim_uses z (rim_rows.mpr t)⟩
  rintro ⟨a,b⟩
  exact pinLift.iff.mp (h.to_power z) w a b
end Frontier

end Xinghan.Plane
