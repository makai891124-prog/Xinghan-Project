import ThirteenCrossSingle
import Closure
import Chordless

/-! 收缩与交叠。一条路进入被收缩的区域任意多次，仍有像路。 -/

namespace Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

theorem outside_walk (p : Walk G.edge K u v) (h : Folded G H A a)
    (miss : ∀ i, K i → ¬A i) : Walk H.edge K u v := by
  induction p with
  | start t => exact .start t
  | step _ e t ih =>
    exact .step ih (.inl (h.outer _ _ (miss _ ih.ends) (miss _ t) (undirect e))) t

theorem from_fold (p : Walk G.edge K a v) (h : Folded G H A a)
    (last : ¬A v) : Walk H.edge K a v := by
  have fa := (reverse_walk p).ends
  induction p with
  | start t => exact .start t
  | @step u v _ e t ih =>
    by_cases m : A u
    · exact .step (.start fa) (.inl (h.front _ _ m last (undirect e))) t
    exact .step (ih m) (.inl (h.outer _ _ m last (undirect e))) t


end Xinghan.Joint.Ordered
