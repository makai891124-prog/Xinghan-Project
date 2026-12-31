import RimProbeGridAssign

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}
variable {I J H : Finset Hue} {r s : Hue}

def gridOrbit (z t : S → Hue) (x : S) (r : {c : Hue // c ≠ z x}) : Finset Hue :=
  Finset.univ.filter (fun s => s ≠ t x ∧ ∃ i, z i = r.val ∧ t i = s)

lemma gridOrbit.mem {a : {c : Hue // c ≠ z x}} :
    s ∈ gridOrbit z t x a ↔ s ≠ t x ∧ ∃ i, z i = a.val ∧ t i = s := by
  simp [gridOrbit]

lemma gridOrbit.outside (t : S → Hue) (W : Finset {c : Hue // c ≠ z x})
    (i : S) : z i ∈ (W.image Subtype.val)ᶜ ∨ t i ∈ insert (t x) (W.biUnion (gridOrbit z t x)) := by
  by_cases h : z i ∈ W.image Subtype.val
  · right
    by_cases a : t i = t x
    · exact Finset.mem_insert.mpr (.inl a)
    obtain ⟨c,k,r⟩ := Finset.mem_image.mp h
    exact Finset.mem_insert.mpr (.inr (Finset.mem_biUnion.mpr
      ⟨c,k,mem.mpr ⟨a,i,r.symm,rfl⟩⟩))
  exact .inl (Finset.mem_compl.mpr h)

lemma gridOrbit.anchor (W : Finset {c : Hue // c ≠ z x}) :
    z x ∈ (W.image Subtype.val)ᶜ := by
  apply Finset.mem_compl.mpr
  intro v
  obtain ⟨c,_,r⟩ := Finset.mem_image.mp v
  exact c.property r

end Frontier

end Xinghan.Plane
