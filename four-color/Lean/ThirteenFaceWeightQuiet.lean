import ThirteenFaceWeightAround

/-! 五圈上的读数由缺失的反向位置锁定在零。若有非零位置，沿相连的真实邻点传播。 -/

namespace Xinghan.Joint.FaceWeight

open Xinghan.Joint.Stream Pulse Shore Surgery Core Bridge Interface Support Linkage Visible Hexagon Split SmallControl BoundaryCore LiftWalk TableCore Eliminate Disc Observed
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

variable {t t' : Face V} {π : V → V}

def quiet (T : V → V → Int) (a : V) := ∀ i, T a i = 0

theorem weights.silence (p : weights fs D T) (w : Fixed.Wheel G v Y)
    (q : Surgery.minimum (cut G v) Y fs) (m : ∀ i, flow D z i = 0)
    (a₀ : touches fs z a) (h : T z a = 0) : quiet T z := by
  intro i
  apply Classical.byContradiction
  intro n
  exact n ((p.around w q m (p.touch n) a₀).trans h)

theorem weights.at_rim (p : weights fs D T) (w : Fixed.Wheel G v Y)
    (q : Surgery.minimum (cut G v) Y fs) (i : Seat)
    (m : ∀ j, flow D (Y i) j = 0) : quiet T (Y i) := by
  have g : (Y i,Y (Shadow.next i)) ∈ border Y := by cases i <;> simp [border,Shadow.next]
  have r : 0 < flow (fs.flatMap sides) (Y i) (Y (Shadow.next i)) := by
    unfold flow
    rw [side_sum q.1 (unit_skew _ _)]
    exact forward_pos g (rim_clean w _ _ g)
  obtain ⟨t,h,e⟩ := List.mem_flatMap.mp (positive_mem r)
  apply p.silence w q m (a := Y (Shadow.next i)) ⟨_,h,.inl e⟩
  exact (p.flat m _).trans (p.away _ _ (no_return (sides_once w q) r))

theorem weights.seen (p : weights fs D T) (n : ¬quiet T z) : Seen fs z := by
  unfold quiet at n
  obtain ⟨a,h⟩ := not_forall.mp n
  exact touched_seen (p.touch h)

end Xinghan.Joint.FaceWeight
