import SeamMinimum
import GlnObservationToolkit

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

/-! Reuse the Xinghan extraction of gln's two cuts at every external word.
Only the charge of a wire is exposed. Its internal state may be arbitrary. -/

open Xinghan.GlnToolkit

namespace Palette
variable {K V : Type} [Field K] [Fintype V] {n : ℕ} (p : Palette K)

abbrev Corners (K V : Type) (n : ℕ) := Word n → Fin 4 → V → V → K

def horizontal (B : Corners K V n) (x : Word n) : K :=
  ∑ w : Bool → V, ∏ s : Bool, ∑ i : V, ∏ b : Bool,
      B x (crossingCorner true s b) (w b) i

def vertical (B : Corners K V n) (x : Word n) : K :=
  ∑ w : Bool → V, ∏ s : Bool, ∑ i : V, ∏ b : Bool,
      B x (crossingCorner false s b) i (w b)

def square (B : Corners K V n) (x : Word n) : K :=
  ∑ u : Bool × Bool → V, ∏ v : Fin 4, B x v (u (false, sdOf v false)) (u (true, sdOf v true))

theorem hv (B : Corners K V n) : horizontal B = vertical B :=
  funext fun x => rowCut_horizontal_eq_vertical (B x)

theorem square_h (B : Corners K V n) : square B = horizontal B := by
  funext x
  simpa only [square,horizontal,↓reduceIte] using rowCut_factorization (B x) true

structure Local (B : Corners K V n) where
  left : Bool → V → K
  right : Bool → V → K
  exposed : Word n → Fin 4 → K
  total_charge : ∀ x, ∑ v, exposed x v = p.charge x
  corner : ∀ x v a b, B x v a b ≠ 0 →
    exposed x v = left (sdOf v false) a + right (sdOf v true) b

include p in
lemma cancel_wires (l r : Bool → K) :
    (∑ v : Fin 4, (l (sdOf v false) + r (sdOf v true))) = 0 := by
  rw [Fin.sum_univ_four]
  change (l true + r true) + (l false + r false) + (l true + r false) +
    (l false + r true) = 0
  calc
    _ = (l true + l true) + (l false + l false) + (r true + r true) + (r false + r false) := by ring
    _ = 0 := by simp [p.twice]

theorem square_exact {B : Corners K V n} (h : p.Local B) : p.Exact (square B) := by
  intro x hx
  apply Finset.sum_eq_zero
  intro u _
  by_contra hprod
  apply hx
  rw [← h.total_charge]
  refine Eq.trans (Finset.sum_congr rfl ?_) (p.cancel_wires
    (fun b => h.left b (u (false,b))) (fun b => h.right b (u (true,b))))
  exact fun v hv => h.corner _ _ _ _ (Finset.prod_ne_zero_iff.mp hprod v hv)

theorem horizontal_exact {B : Corners K V n} (h : p.Local B) :
    p.Exact (horizontal B) := by rw [← square_h]; exact p.square_exact h

theorem two_cuts (hn : 3 ≤ n) {B : Corners K V n} (h : p.Local B) (r : Table K n) :
    (∃ x, horizontal B x ≠ 0 ∧ r x ≠ 0) ↔
    ∃ d, keep d ∧ cost d ≤ 2*n-3 ∧
      p.moment (fun x => vertical B x * r x) d ≠ 0 := by
  rw [← hv]
  exact p.glue hn _ _ (p.horizontal_exact h)

end Palette
end Xinghan.Boundary
