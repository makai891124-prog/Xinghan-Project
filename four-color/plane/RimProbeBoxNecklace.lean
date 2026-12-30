import RimProbeBoxBeltSize

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {I : Type} {s : I → I}

abbrev necklace (n : ℕ) := Patched (Belt (Fin (n+3))) (Fin (n+3))

def aroundBelt (n : ℕ) := beltAssembly (fun i : Fin (n+3) => i+1)

theorem aroundBelt.unbounded (n : ℕ) :
    (aroundBelt n).card + 6 = 3 * Fintype.card (necklace n) ∧
    (legalPanel (aroundBelt n)).Nonempty ∧
    (∀ m, tipCount (aroundBelt n).toList m % 2 = 1 → n+3 ≤ (∑ v, m v)) ∧
    (∃ m j, tipCount (aroundBelt n).toList m % 2 = 1 ∧ (∑ v, m v) = 6 + 3*j ∧
      16 * 4^j ≤ (legalPanel (aroundBelt n)).card ∧ ∀ v, m v ≤ 3) := by
  let r := fun i : Fin (n+3) => i+1
  obtain ⟨a,c⟩ := beltAssembly.size r
  have d : (aroundBelt n).card + 6 = 3 * Fintype.card (necklace n) := by
    change (beltAssembly r).card + 6 = 3 * Fintype.card (Patched (Belt (Fin (n+3))) (Fin (n+3)))
    rw [a,c]
    omega
  have l := beltAssembly.live r
  refine ⟨d,l,?_,(tipCount.test TwoBits.naming d).mp l⟩
  intro m k
  simpa only [Fintype.card_fin] using beltAssembly.low r m k
end Frontier

end Xinghan.Plane
