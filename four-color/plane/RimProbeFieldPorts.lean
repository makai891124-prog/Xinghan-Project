import RimProbeFieldMoment

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V K : Type} [CommRing K] [IsDomain K]
variable {i j k : Hue} {f g : V → Hue} {z : Hue → K}
variable {E : Finset (V × V)} {A : Finset (V → Hue)}
variable {m : V → ℕ}

variable {R : V → V → Prop} {S : Finset V} {x a : V} {p : Fin 5 → V}


def recordDots (R : V → V → Prop) (S : Finset V) :=
  (Finset.univ : Finset (S × S)).filter (fun e => R (e.1 : V) (e.2 : V))

lemma recordDots.mem {e : S × S} : e ∈ recordDots R S ↔ R (e.1 : V) (e.2 : V) := by
  simp only [recordDots,Finset.mem_filter,Finset.mem_univ,true_and]

lemma recordDots.size (R : V → V → Prop) (S : Finset V) :
    (recordDots R S).card = edgeEnds R S := by
  rw [←netArcs.book]
  let q (e : S × S) := ((e.1 : V),(e.2 : V))
  have h : Injective q := by
    rintro ⟨a,b⟩ ⟨c,d⟩ t
    simp [q] at t
    exact Prod.ext t.1 t.2
  have p : (recordDots R S).image q = netArcs R S := by
    ext ⟨a,b⟩
    rw [netArcs.mem,Finset.mem_image]
    constructor
    · rintro ⟨⟨i,j⟩,t,k⟩
      have s : (i : V) = a ∧ (j : V) = b := Prod.mk.inj k
      rw [←s.1,←s.2]
      exact ⟨i.2,j.2,mem.mp t⟩
    rintro ⟨u,v,t⟩
    exact ⟨(⟨a,u⟩,⟨b,v⟩),mem.mpr t,rfl⟩
  rw [←p,Finset.card_image_of_injective _ h]

def arcPorts (R : V → V → Prop) (S : Finset V) :=
  (recordDots R S).filter fun e => Fintype.equivFin S e.1 < Fintype.equivFin S e.2

lemma arcPorts.mem {e : S × S} : e ∈ arcPorts R S ↔
    R (e.1 : V) (e.2 : V) ∧ Fintype.equivFin S e.1 < Fintype.equivFin S e.2 := by
  rw [arcPorts,Finset.mem_filter,recordDots.mem]
end Frontier

end Xinghan.Plane
