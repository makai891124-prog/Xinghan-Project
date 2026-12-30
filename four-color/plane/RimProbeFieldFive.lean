import RimProbeFieldRim

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {S : Finset V}
variable {x : V} {p : Fin 5 → V} {f : V → Hue}

def oddAtFive {U : Type} [Fintype U] (E : Finset (U × U)) (w : Fin 5 → U) : Prop :=
  ∃ m j, tipPairs E.toList m w % 2 = 1 ∧ (∑ v, m v) = 6 + 3 * j ∧ ∀ v, m v ≤ 3

theorem FullFan.port_odd (h : FullFan R x p) (g : Neighbours R) (s : CoversNames R S)
    (t : (arcPorts R (S.erase x)).card + 8 = 3 * Fintype.card ↥(S.erase x)) :
    oddAtFive (arcPorts R (S.erase x)) (h.portRing g s) ↔ CanUse R Quad := by
  rw [←h.port_close g s]
  constructor
  · rintro ⟨m,j,u,_⟩
    have w := (openSignal.parity _ _ TwoBits.naming _).mpr u
    by_contra! l
    exact w (Finset.sum_eq_zero fun a t' => by
      have k := (h.port_cycle g s a t').opens TwoBits.naming
      have v := not_ne_iff.mp (mt k.mp (l a t'))
      rw [v,mul_zero])
  intro y
  obtain ⟨m,j,d,k,_,v⟩ := (tipPairs.test TwoBits.naming t (h.port_cycle g s)).mp y
  exact ⟨m,j,d,k,v⟩

def OddFiveGoal : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V)
    (g : Neighbours R), Drawn R → ∀ (s : CoversNames R S) (x : V)
    (p : Fin 5 → V) (h : FullFan R x p),
    (arcPorts R (S.erase x)).card + 8 = 3 * Fintype.card ↥(S.erase x) →
    oddAtFive (arcPorts R (S.erase x)) (h.portRing g s)

theorem odd_five_iff : OddFiveGoal ↔ SignGoal := by
  constructor
  · intro l
    apply signs_of_remaining
    intro V _ R S z _ _ _
    obtain ⟨x,m,e⟩ := critical_five z.toCriticalNet
    obtain ⟨p,h⟩ := z.fan m e
    have u := l R S z.simple z.drawn z.names x p h (h.port_size z)
    exact z.failure ((h.port_odd z.simple z.names (h.port_size z)).mp u)
  intro sol V _ R S g d s x p h t
  exact (h.port_odd g s t).mpr (colours_of_signs sol g d)

theorem real_plane_of_odd_five (l : OddFiveGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (odd_five_iff.mp l)
end Frontier

end Xinghan.Plane
