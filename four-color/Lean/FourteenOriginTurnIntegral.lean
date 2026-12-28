import FourteenOriginTurnSum

/-! 把原点的相对位置逐边积分，反向只要求模四相消。 -/

namespace Xinghan.Joint.OriginTurn

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color)
variable {V : Type} {G : Graph V} {x y z u v w : V} {α β γ : Color}
open MovingOrigin (Point Place Chart origin shift rotate view frame quadrant
  report upper lower mate cw ccw across pair choose)
variable {p q o r b : Point} {d k : Int} {c : Chart} {j : Place}

open Xinghan.Boundary (Proper Colorable)
variable {f g : V → Color} {s l : List V}

open OriginAtlas (Space joined aligned coherent cluster)

open OriginWalk (Positions Trace returns paired base sources start carries)
variable {P : Positions G}

noncomputable def edge (P : Positions G) (x y : V) : Int :=
  if h : G.edge x y then charge (P x y h) else 0

theorem edge_eq (P : Positions G) (e : G.edge x y) :
    edge P x y = charge (P x y e) := dite_eq_left e

theorem step (P : Positions G) (e : G.edge x y) : Sum P x y (edge P x y) := by
  have k := (Sum.stay (P := P) x).step e
  rwa [Int.zero_add,← edge_eq P e] at k

theorem extend (h : Sum P x y k) (e : G.edge y z) : Sum P x z (k + edge P y z) := by
  rw [edge_eq _ e]
  exact h.step e

theorem triangle (a : flat P) (e : G.edge x y) (f : G.edge y z) (g : G.edge z x) :
    4 ∣ edge P x y + edge P y z + edge P z x :=
  Int.dvd_iff_emod_eq_zero.mpr (a _ _ (extend (extend (step _ e) f) g))

theorem skew (a : flat P) : Gauge.skew G 4 (edge P) :=
  fun _ _ e => Int.dvd_iff_emod_eq_zero.mpr (a _ _ (extend (step _ e) (G.symm e)))

theorem integrate {w : V → Int}
    (h : ∀ x y, G.edge x y → 4 ∣ edge P x y - (w y - w x)) (a : Sum P x y k) :
    4 ∣ k - (w y - w x) := by
  induction a with
  | stay => omega
  | @step b c m _ e ih =>
    rw [← edge_eq P e]
    have z := h _ _ e
    omega

theorem from_primitive (h : Gauge.primitive G 4 (edge P)) : flat P := by
  obtain ⟨w,k⟩ := h
  intro x m e
  have t := integrate k e
  omega

theorem to_primitive (a : flat P) : Gauge.primitive G 4 (edge P) := by
  refine ⟨fun x => tag (OriginWalk.color P x),?_⟩
  intro x y h
  dsimp only
  rw [edge_eq _ h,← OriginWalk.consistent (zero_iff.mp a) _ _ h,angle]
  omega

theorem iff_primitive : flat P ↔ Gauge.primitive G 4 (edge P) :=
  ⟨to_primitive,from_primitive⟩

end Xinghan.Joint.OriginTurn
