import RimProbeWholeWindow

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {b : Bool} {w : I → Hue} {s : Bool → ℤ}
variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T : Tables V} {f : V → Hue}

variable {a d m : I} {L : I → Prop} {p : I → Bool}

variable {U : Finset I} {price : (I → Hue) → ℤ}

lemma inner_move (z : Batch b A u (live I) T)
    (t : whole (pullDisk A u) (· ∈ U)) (g : V → Hue) :
    moveAll b A u (live I) (· ∈ U) g ∘ u = untilAt b (· ∈ U) (g ∘ u) :=
  funext fun i => moves_here z t g i trivial

lemma inner_swap_sum (z : Batch b A u (live I) T)
    (t : whole (pullDisk A u) (· ∈ U)) (price : (I → Hue) → ℤ) :
    (∑ f ∈ T, price (untilAt b (· ∈ U) (f ∘ u))) = ∑ f ∈ T, price (f ∘ u) := by
  have r := move_stays z t
  apply Finset.sum_nbij' _ _ r r (fun f _ => inverse_until _ _ _) (fun f _ => inverse_until _ _ _)
  intro f _
  rw [inner_move z t]

/-- The block is selected in a slice with the whole projected colouring
    fixed. It is the same block for every row in that slice. -/
theorem one_window [Fintype I] (z : Batch b A u (live I) T)
    (lo : ∀ w, a ≤ w) (hi : ∀ w, w ≤ d) (v : f ∈ T)
    (t : twoTurns (lane b ∘ f ∘ u)) :
    ∃ U, InnerWindow (lane b ∘ f ∘ u) a d U ∧ whole (pullDisk A u) (· ∈ U) :=
  whole_window z.disk lo hi (fun _ _ e => z.agree _ v e) t

end Frontier

end Xinghan.Plane
