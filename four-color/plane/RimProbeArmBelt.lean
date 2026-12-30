import RimProbeArmSum

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K I : Type} [CommRing K] [IsDomain K]
variable {s : I → I}

omit [IsDomain K] in
lemma portProduct7 (r : Fin 7 → K) :
    (∏ j, r j) = r 0 * r 1 * r 2 * r 3 * r 4 * r 5 * r 6 := by
  rw [show (Finset.univ : Finset (Fin 7)) = {0,1,2,3,4,5,6} by decide]
  simp [mul_assoc]

def armEdge (s : I → I) (v : Belt I → K) (i : I) :=
  rowEdge (v northPeg) (v southPeg) (v (upperPeg i)) (v (leftPeg i)) (v (rightPeg i))
    (v (upperPeg (s i))) (v (leftPeg (s i)))

def armTest (s : I → I) (v : Belt I → K) (i : I) :=
  rowTest (v northPeg) (v (upperPeg i)) (v (leftPeg i)) (v (rightPeg i)) (v (upperPeg (s i)))

def pegTerm (v : Belt I → K) (i : I) :=
  oneRow (v northPeg) (v southPeg) (v (upperPeg i)) (v (leftPeg i)) (v (rightPeg i))

omit [IsDomain K] in
lemma armTest.read (b : Hue ≃ K) (s : I → I) (f : Belt I → Hue) (i : I) :
    checkSide b (f ∘ beltGate s i) = armTest s (b ∘ f) i := by
  simp only [checkSide,armTest,rowTest,Function.comp_apply,b.injective.eq_iff]
  rfl

variable [Fintype I]

lemma beltBase.product (b : Hue ≃ K) (s : I → I) (f : Belt I → Hue) :
    edgeReading (beltBase s) b f = ∏ i, armEdge s (b ∘ f) i := by
  unfold edgeReading beltBase
  rw [Finset.prod_image (beltEdge.inj s).injOn,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [portProduct7]
  simp only [huePower.minus b]
  rfl
end Frontier

end Xinghan.Plane
