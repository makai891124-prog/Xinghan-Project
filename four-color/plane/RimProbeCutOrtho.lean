import RimProbeCutMinimum

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

def bitSign (p q : Bool) : ℤ := if p && q then -1 else 1

lemma bitSign.mix : ∀ a b c, bitSign a c * bitSign b c = bitSign (a ^^ b) c := by
  decide

lemma bitSign.ortho (a b : Bool) :
    (∑ c, bitSign a c * bitSign b c) = if a = b then (2 : ℤ) else 0 := by
  rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
  cases a <;> cases b <;> simp [bitSign]

variable [Fintype V]

def signRow (x r : V → Bool) : ℤ := ∏ i, bitSign (x i) (r i)

lemma signRow.mix (x y r : V → Bool) :
    signRow x r * signRow y r = signRow (shadeMix x y) r := by
  simp only [signRow,←Finset.prod_mul_distrib,bitSign.mix,shadeMix]

theorem signRow.ortho (x y : V → Bool) :
    (∑ r, signRow x r * signRow y r) = if x = y then (2 : ℤ)^Fintype.card V else 0 := by
  simp only [signRow,←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun i c => bitSign (x i) c * bitSign (y i) c)]
  simp only [bitSign.ortho,Finset.prod_ite_zero]
  simp [funext_iff]
end Frontier

end Xinghan.Plane
