import ThirteenBoundaryRegion

/-! 完整图、删点图与补接两根后的图共用原面表。对边出现次数只在原图上统计。 -/

namespace Xinghan.Joint.Shore

open Xinghan.Joint.Stream Pulse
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

def rooted (H : Graph V) (J : V → Prop) (Y : Seat → V) (h : V → Bool) :=
  (region H J h (Y .p) (Y .r) ∧ region H J h (Y .r) (Y .s)) ∨
  (region H J h (Y .p) (Y .q) ∧ region H J h (Y .q) (Y .r) ∧ region H J h (Y .s) (Y .t))

theorem rooted.null (m : rooted H J Y h) (x y : V) :
    total (border Y) (pairW H J h x y) = 0 := by
  rcases m with ⟨p,q⟩|⟨p,q,r⟩
  · exact rim_three (pair_skew _ _ _ _ _) (p.twin x y) (q.twin x y)
  exact rim_split (pair_skew _ _ _ _ _) (p.twin x y) (q.twin x y) (r.twin x y)

theorem rooted.balance (m : rooted H J Y h) (surf : Surface G.edge Y fs)
    (off : ∀ i, ¬J (Y i)) (sub : ∀ i j, G.edge i j → H.edge i j) (M : V → Prop) (x y : V) :
    flux (belt fs J M) (region H J h x) (region H J h y) +
      flux (belt fs J (fun i => ¬M i)) (region H J h x) (region H J h y) = 0 :=
  (belt_border surf off (pair_flat sub J h x y) (pair_skew _ _ _ _ _) M).trans (m.null x y)

theorem rooted.reply (m : rooted H J Y h) (surf : Surface G.edge Y fs)
    (off : ∀ i, ¬J (Y i)) (sub : ∀ i j, G.edge i j → H.edge i j)
    (k : 0 < flux (belt fs J M) (region H J h x) (region H J h y)) :
    ∃ a b, region H J h x a ∧ region H J h y b ∧
      flow (belt fs J (fun i => ¬M i)) a b < 0 := by
  have := m.balance surf off sub M x y
  exact take_neg (by omega)

end Xinghan.Joint.Shore
