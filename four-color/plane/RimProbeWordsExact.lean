import RimProbeWordsCritical

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Canopy
variable {n : ℕ} {a b c : Hue} {u : List Hue} {P S : List Hue → Prop}
variable {V : Type} {R : V → V → Prop} {x : V} {p : Fin 5 → V}
variable {f : V → Hue} {K : Finset V} {w : Fin 5 → Hue} {s : Fin 5}

/-- Exclude just one exact support, not each smaller support separately.
    No count or boundary outsider is assumed here. -/
def ExactTableGoal :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop), Neighbours R → Drawn R →
    ∀ (x : V) (p : Fin 5 → V), FullFan R x p →
    ¬ (∀ l, fanWords R x p l ↔ l.length = 5 ∧ fourWords l)

theorem exact_table_iff : ExactTableGoal ↔ SignGoal := by
  constructor
  · intro t
    apply signs_of_remaining
    intro V _ R K z _ _ _
    obtain ⟨v,m,e⟩ := critical_five z.toCriticalNet
    obtain ⟨p,h⟩ := z.fan m e
    exact t R z.simple z.drawn v p h (h.full_words z.toCriticalNet)
  intro sol V _ R g d x p h e
  obtain ⟨l,s,c,w⟩ := (h.ink_iff g).mp (colours_of_signs sol g d)
  exact w (((e l).mp s).2.2 c)

theorem real_plane_of_exact (t : ExactTableGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (exact_table_iff.mp t)
end Frontier

end Xinghan.Plane
