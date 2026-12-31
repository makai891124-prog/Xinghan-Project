import RimProbeEvenLift

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Fin.CommRing Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {r w : S → Bool} {e : S × S} {i j : D}

def flatMark (b : Bool) : ℤ := if b then 1 else 0

lemma flatMark.swap (a b : Bool) :
    flatMark (decide (a = b)) + flatMark (decide (b = a)) =
      2 * (if a = b then 1 else 0) := by
  cases a <;> cases b <;> decide

def FlatPrint.score (p : FlatPrint R S G k) (r : S → Bool) (i : D) : ℤ :=
  flatMark (p.mask r i)

theorem FlatPrint.count (p : FlatPrint R S G k) (r : S → Bool) :
    (∑ i, p.score r i) = 2 * (shadeGap (arcPorts R S) r : ℤ) := by
  have q := p.both (fun e => flatMark (decide (r e.1 = r e.2)))
  change (∑ i, p.score r i) = ∑ e ∈ arcPorts R S,
    (flatMark (decide (r e.1 = r e.2)) + flatMark (decide (r e.2 = r e.1))) at q
  rw [q]
  simp only [flatMark.swap,←Finset.mul_sum,Finset.sum_boole,shadeGap]

lemma flatMark.nonempty : ∀ a b c : Bool,
    1 ≤ flatMark (decide (a = c)) + flatMark (decide (b = a)) + flatMark (decide (c = b)) := by
  decide

lemma flatMark.one : ∀ a b c : Bool, flatMark a + flatMark b + flatMark c = 1 → oneOf a b c := by
  unfold oneOf
  decide

end Frontier

end Xinghan.Plane
