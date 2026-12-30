import RimProbePortRead

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Canopy Kempe Xinghan.Cuts
variable {w r u : Fin 5 → Hue} {a b c d e : Hue} {i j s : Fin 5}
variable {V : Type} {R : V → V → Prop} {x : V} {p : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue}

lemma four_offsets (a b c : Hue) (x : a ≠ b) (y : b ≠ c) (z : a ≠ c) :
    FourNames q0 (Cuts.diff b a) (Cuts.diff c b) (Cuts.diff a c) := by
  have d : ∀ i j k : Hue, i ≠ j → j ≠ k → i ≠ k →
      q0 ≠ Cuts.diff j i ∧ q0 ≠ Cuts.diff k j ∧ q0 ≠ Cuts.diff i k ∧
      Cuts.diff j i ≠ Cuts.diff k j ∧ Cuts.diff j i ≠ Cuts.diff i k ∧
      Cuts.diff k j ≠ Cuts.diff i k := by decide
  obtain ⟨m,n,l,u,v,r⟩ := d a b c x y z
  exact ⟨m,n,l,u,v,r⟩

lemma pentagram.rotate (h : goodWord w) (s : Fin 5) : goodWord (ringShift w s) := by
  intro j
  simpa only [ringShift,nxt,← add_assoc] using h (s+j)

lemma pentagram.onto : Surjective (ringShift w s) ↔ Surjective w := by
  constructor
  · intro h y
    obtain ⟨j,rfl⟩ := h y
    exact ⟨s+j,rfl⟩
  intro h y
  obtain ⟨j,rfl⟩ := h y
  exact ⟨j-s,by simp [ringShift]⟩

lemma pentagram.place (h : goodWord w) :
    ∃ s, ringShift w s 1 = ringShift w s 3 := by
  obtain ⟨s,t⟩ := some_spot h
  refine ⟨s,?_⟩
  simpa only [spot,nxt,ringShift,add_assoc,show (1:Fin 5)+(1+1)=3 by rfl] using t

lemma pentagram.distinct (h : goodWord w) (v : w 1 = w 3) :
    Surjective w ↔ w 0 ≠ w 2 ∧ w 2 ≠ w 4 := by
  constructor
  · intro a
    obtain ⟨b,d,e,f⟩ := three_miss (w 0) (w 1) (w 4)
    obtain ⟨i,rfl⟩ := a b
    have l : i = 2 := by
      match i with
      | 0 => exact (d rfl).elim
      | 1 => exact (e rfl).elim
      | 2 => rfl
      | 3 => exact (e v.symm).elim
      | 4 => exact (f rfl).elim
    exact l ▸ (show w 0 ≠ w i ∧ w i ≠ w 4 from ⟨d.symm,f⟩)
  rintro ⟨d,e⟩ b
  have l : w 1 ≠ w 4 := fun e => h 3 (v.symm.trans e)
  have t : FourNames (w 0) (w 1) (w 2) (w 4) := ⟨h 0,d,(h 4).symm,h 1,l,e⟩
  rcases four_cover t b with r|r|r|r
  · exact ⟨0,r.symm⟩
  · exact ⟨1,r.symm⟩
  · exact ⟨2,r.symm⟩
  · exact ⟨4,r.symm⟩
end Frontier

end Xinghan.Plane
