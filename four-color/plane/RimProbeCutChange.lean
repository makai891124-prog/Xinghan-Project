import RimProbeCutFix

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

lemma interiorCut.difference (E : Finset (V × V)) (x y z : V → Bool) (a : V × V) :
    a ∈ interiorCut E x (shadeMix y z) ↔
      ¬(a ∈ uncovered E x y ↔ a ∈ uncovered E x z) := by
  simp only [interiorCut.mem,uncovered.mem,shadeMix]
  have p : (y a.1 ^^ z a.1) ≠ (y a.2 ^^ z a.2) ↔
      ¬(y a.1 = y a.2 ↔ z a.1 = z a.2) :=
    (by decide : ∀ u v w l : Bool, (u ^^ w) ≠ (v ^^ l) ↔ ¬(u = v ↔ w = l)) _ _ _ _
  rw [p]
  tauto

lemma uncovered.change (E : Finset (V × V)) (x y z : V → Bool) (a : V × V) :
    a ∈ uncovered E x (shadeMix y z) ↔
      ¬(a ∈ uncovered E x y ↔ a ∈ interiorCut E x z) := by
  simp only [interiorCut.mem,uncovered.mem,shadeMix]
  have p : (y a.1 ^^ z a.1) = (y a.2 ^^ z a.2) ↔
      (y a.1 = y a.2 ↔ z a.1 = z a.2) :=
    (by decide : ∀ u v w l : Bool, (u ^^ w) = (v ^^ l) ↔ (u = v ↔ w = l)) _ _ _ _
  rw [p]
  unfold Ne
  tauto
end Frontier

end Xinghan.Plane
