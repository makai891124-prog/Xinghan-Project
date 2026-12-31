import RimProbeCutPartner

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable [Fintype V] {A B C : Finset (V → Bool)}

variable {e : V × V}

def topPair (E : Finset (V × V)) (t : ℕ) (x : V → Bool) (e : V × V) :=
  (shadeSet E t).filter fun y => uncovered E x y = {e}

def missedOnly (E : Finset (V × V)) (x : V → Bool) (e : V × V) :=
  Finset.univ.filter fun y => uncovered E x y = {e}

def fixedRows (E : Finset (V × V)) (x : V → Bool) :=
  Finset.univ.filter fun z => interiorCut E x z = ∅

lemma topPair.mem : y ∈ topPair E t x e ↔ y ∈ shadeSet E t ∧ uncovered E x y = {e} :=
  Finset.mem_filter

lemma missedOnly.mem : y ∈ missedOnly E x e ↔ uncovered E x y = {e} := by
  simp [missedOnly]

lemma fixedRows.mem : y ∈ fixedRows E x ↔ interiorCut E x y = ∅ := by
  simp [fixedRows]

theorem MaximalNet.chosen (z : MaximalNet R S) {e : S × S}
    (p : e ∈ arcPorts R S) :
    let E := arcPorts R S
    let A := shadeSet E (S.card-2)
    ∃ x ∈ A, ∃ y ∈ A, uncovered E x y = {e} := by
  obtain ⟨x,u,a⟩ := z.cut_repair p
  exact ⟨x,u,z.two_cuts p u a⟩
end Frontier

end Xinghan.Plane
