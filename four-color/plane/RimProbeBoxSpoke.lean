import RimProbeBoxJoin

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K : Type} [CommRing K]
variable {b : Hue ≃ K}

def spokeWeight (u v z t : K) := (t+u)*(t+v)*(t+z)

def spokeBox (u v z t : K) := barBox (t+u) (t+v) (spokeWeight u v z t)

def spokeData (u v z : K) : Box2 K := ⟨z+u,1,(u+v)^2,z+v⟩

variable [IsDomain K]

omit [IsDomain K] in
theorem spokeWeight.moment (b : Hue ≃ K) (u v z : K) (d : ℕ) :
    (∑ i, spokeWeight u v z (b i) * b i ^ d) =
    huePower b (3+d) + (u+v+z) * huePower b (2+d) +
    (u*v+v*z+z*u) * huePower b (1+d) + u*v*z * huePower b d := by
  simp only [huePower,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [pow_add,spokeWeight]
  ring

theorem spokeWeight.first (b : Hue ≃ K) (u v z : K) :
    (∑ i, spokeWeight u v z (b i)) = 1 ∧
    (∑ i, spokeWeight u v z (b i) * b i) = u+v+z ∧
    (∑ i, spokeWeight u v z (b i) * (b i)^2) = u*v+v*z+z*u := by
  have q := huePower.silent b 0 (by decide)
  have r := huePower.silent b 1 (by decide)
  have s := huePower.silent b 2 (by decide)
  have d := spokeWeight.moment b u v z 0
  have e := spokeWeight.moment b u v z 1
  have f := spokeWeight.moment b u v z 2
  simp only [Nat.reduceAdd,pow_zero,pow_one,mul_zero,add_zero,zero_add,mul_one,
    q,r,s,huePower.three,huePower.silent4,huePower.silent5] at d e f
  exact ⟨d,e,f⟩
end Frontier

end Xinghan.Plane
