import RouteCount

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}
variable {P Q : V → Prop} {c d : V} {L M : Finset V}
variable {f : V → Hue} {u v w : Hue} {A : Reduction.Graph V}
open Fin.CommRing
variable {E H : Finset (V × V)}
variable [Fintype V]

def routed (K : Finset V) (a b : V) (E : Finset (V × V)) (v : Hue) :=
  (properBatch K b E).filter (colourRoute E a b v)

theorem path_numbers (na : a ∉ K) (nv : v ≠ black) (nw : v ≠ white)
    (b : V) (E : Finset (V × V)) :
    (properBatch K b E).card + siteCount (routed K a b E v) a v =
      siteCount (routed K a b E v) a white + 3 * siteCount (properBatch K b E) a v := by
  have s := remaining_size na nv nw b E
  have q := divide_site (properBatch K b E) v a (colourRoute E a b v)
  have t := divide_site (properBatch K b E) white a (colourRoute E a b v)
  have u := unlinked_balance (K:=K) nv a b E
  unfold routed
  dsimp only at s u
  have count {n i j l r g h : ℕ} (size : n = i + 2 * j)
      (right : j = r + g) (left : i = l + h) (matchFree : h = g) :
      n + r = l + 3 * j := by omega
  exact count s q t u

/-- In F₃ the signed sum of connected spanning subgraphs agrees with
    the imbalance of even versus odd two-colour connections. -/
theorem signed_routes (na : a ∉ K) (nb : b ∉ K) (d : dry K E)
    (nv : v ≠ black) (nw : v ≠ white) :
    spanSum K b E + (siteCount (routed K a b E v) a v : Digit) =
      (siteCount (routed K a b E v) a white : Digit) := by
  have h := congrArg (fun n : ℕ => (n : Digit)) (path_numbers na nv nw b E)
  simp only [Nat.cast_add,Nat.cast_mul,show ((3 : ℕ) : Digit) = 0 from rfl,
    zero_mul,add_zero,properBatch,spanning_count nb d] at h
  exact h

/-- For any prescribed pair of vertices and prescribed two colours.
    The witnessing proper three-colouring can depend on the pair. -/
theorem link_from_sum (na : a ∉ K) (nb : b ∉ K) (d : dry K E)
    (nv : v ≠ black) (nw : v ≠ white) (s : spanSum K b E ≠ 0) :
    ∃ f ∈ properBatch K b E, colourRoute E a b v f := by
  by_contra no
  have h := signed_routes na nb d nv nw
  have r : routed K a b E v = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f t
    exact no ⟨f,Finset.mem_filter.mp t⟩
  exact s (by simpa only [r,siteCount,Finset.filter_empty,Finset.card_empty,
    Nat.cast_zero,add_zero] using h)

end Xinghan.Plane
