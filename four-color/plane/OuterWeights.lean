import SixWheel

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {A : Reduction.Graph V} {x a b c d e z : V} {f : V → Hue}

lemma six_flow_point (k : SixWheel A x a b c d e z) (bad : ¬ Boundary.Colorable A.edge)
    (h : Fixed.Good A x f) :
    tally (flank A x a z b f) + tally (flank A x b a c f) =
      tally (flank A x d c e f) + tally (flank A x e d z f) := by
  have u := turn_hex (turn_hex (turn_hex k))
  rw [flank_hex k,flank_hex (turn_hex k),flank_hex u,flank_hex (turn_hex u)]
  exact opposite_pair (every_six k bad h)

lemma common_hex (k : SixWheel A x a b c d e z) : Shared A x a z b :=
  ⟨(k.rim.2 _).mp (by simp),(k.rim.2 _).mp (by simp),(k.rim.2 _).mp (by simp),
    A.symm k.za.1,k.ab.1⟩

variable [Fintype V]

theorem six_flow (k : SixWheel A x a b c d e z) (bad : ¬ Boundary.Colorable A.edge) :
    edgeWeight A x a z b + edgeWeight A x b a c =
      edgeWeight A x d c e + edgeWeight A x e d z := by
  unfold edgeWeight
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl
    (fun f h => six_flow_point k bad ((whole_stable _ _).valid f h))

/-- Four different blank locations in one graph. The paired equality is
    forced by the fifth, central blank. The flank arguments can be reversed. -/
theorem outer_weights (k : SixWheel A x a b c d e z) (bad : ¬ Boundary.Colorable A.edge) :
    edgeWeight A a x z b + edgeWeight A b x a c =
      edgeWeight A d x c e + edgeWeight A e x d z := by
  have u := turn_hex (turn_hex (turn_hex k))
  rw [←common_weight (common_hex k),←common_weight (common_hex (turn_hex k)),
    ←common_weight (common_hex u),←common_weight (common_hex (turn_hex u))]
  exact six_flow k bad

theorem imbalance_colours (k : SixWheel A x a b c d e z)
    (gap : edgeWeight A a x z b + edgeWeight A b x a c ≠
      edgeWeight A d x c e + edgeWeight A e x d z) : Boundary.Colorable A.edge := by
  by_contra bad
  exact gap (outer_weights k bad)

end Xinghan.Plane
