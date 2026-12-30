import RimProbeFieldGoal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {S : Finset V}
variable {x : V} {p : Fin 5 → V} {f : V → Hue}

def FullFan.portRing (h : FullFan R x p) (g : Neighbours R) (s : CoversNames R S)
    (i : Fin 5) : ↥(S.erase x) :=
  ⟨p i,Finset.mem_erase.mpr ⟨(g.diff _ _ (h.spoke i)).symm,(s _ _ (h.spoke i)).2⟩⟩

lemma FullFan.port_cycle (h : FullFan R x p) (g : Neighbours R) (s : CoversNames R S)
    (a : ↥(S.erase x) → Hue) (t : a ∈ legalPanel (arcPorts R (S.erase x))) :
    rimCycleOK (a ∘ h.portRing g s) := fun i =>
  (arcPorts.proper g).mp (legalPanel.mem.mp t) _ _ (h.next_five i)

theorem FullFan.port_close (h : FullFan R x p) (g : Neighbours R) (s : CoversNames R S) :
    (∃ f ∈ legalPanel (arcPorts R (S.erase x)), canClose (h.portRing g s) f) ↔
      CanUse R Quad := by
  constructor
  · rintro ⟨a,t,i,r⟩
    let F := fun v => if k : v ∈ S.erase x then a ⟨v,k⟩ else q0
    have c (j : Fin 5) : F (p j) = (a ∘ h.portRing g s) j := by
      simp only [F,dite_eq_left (show p j ∈ S.erase x from (h.portRing g s j).2)]
      rfl
    refine split_paint (f:=F) (x:=x) (c:=i) g ?_ ?_
    · intro v e
      obtain ⟨j,rfl⟩ := h.full v e
      rw [c]
      exact r j
    intro u v e
    have l : u ∈ S.erase x := Finset.mem_erase.mpr ⟨e.1,(s _ _ e.2.2).1⟩
    have k : v ∈ S.erase x := Finset.mem_erase.mpr ⟨e.2.1,(s _ _ e.2.2).2⟩
    have d := (arcPorts.proper g).mp (legalPanel.mem.mp t) ⟨u,l⟩ ⟨v,k⟩ e.2.2
    simpa only [F,dite_eq_left l,dite_eq_left k] using d
  intro e
  obtain ⟨a,t⟩ := palette_iff.mp e
  refine ⟨fun i => a i,legalPanel.mem.mpr
    ((arcPorts.proper g).mpr (fun u v d => t u v d)),a x,?_⟩
  intro i
  exact (t _ _ (h.spoke i)).symm
end Frontier

end Xinghan.Plane
