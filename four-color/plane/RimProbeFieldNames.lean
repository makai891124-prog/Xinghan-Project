import RimProbeFieldBits

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {S : Finset V}
variable {x : V} {p : Fin 5 → V} {f : V → Hue}

lemma legalPanel.mem {U : Type} [Fintype U] {F : Finset (U × U)}
    {a : U → Hue} : a ∈ legalPanel F ↔ edgeLegal F a :=
  ⟨fun t => (legalPanel.closed _).legal _ t,
    fun t => Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩⟩

theorem arcPorts.palette (g : Neighbours R) (s : CoversNames R S) :
    (legalPanel (arcPorts R S)).Nonempty ↔ CanUse R Quad := by
  rw [palette_iff]
  constructor
  · rintro ⟨a,t⟩
    let F := fun v => if k : v ∈ S then a ⟨v,k⟩ else q0
    refine ⟨F,?_⟩
    intro u v d
    obtain ⟨j,k⟩ := s _ _ d
    have h := (arcPorts.proper g).mp ((legalPanel.closed _).legal a t)
    simpa [F,j,k] using h ⟨u,j⟩ ⟨v,k⟩ d
  rintro ⟨a,t⟩
  exact ⟨fun v => a v,legalPanel.mem.mpr
    ((arcPorts.proper g).mpr (fun u v d => t u v d))⟩

theorem MaximalNet.port_size [Fintype V] (z : MaximalNet R S) :
    (arcPorts R S).card + 6 = 3 * Fintype.card ↥S := by
  have u := z.darts_exact
  have v := arcPorts.size z.simple S
  rw [Fintype.card_coe]
  omega
end Frontier

end Xinghan.Plane
