import SpinTotals

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

variable {a b c d i x y : V} {T : Tables V} {f g : V → Hue}

variable [Fintype V]

theorem two_costs (z : Pent R a c d b i) (m : Flexible (allEdges R) T)
    (p : ∀ f ∈ T, Kempe.Proper R f) (r : ∀ g ∈ T, usesAll a c d b i g) :
    (T.card : ℚ) = sCount R T a b * 18 + dCount R T a b * 6 ∧
    (T.card : ℚ) = sCount R T a b * (-30) + dCount R T a b * 30 := by
  constructor
  · rw [← tariff]
    have e := dark_only (j:=0) (k:=2) (short_rim z) m (by intro j; omega) (by intro j; omega)
    refine e.symm.trans (Finset.sum_congr rfl ?_)
    intro f t
    obtain ⟨v,h⟩ := Finset.mem_filter.mp t
    exact short_cost z m (p f v) r v h
  · rw [← tariff]
    have e := dark_only (j:=0) (k:=3) (long_rim z) m (by intro j; omega) (by intro j; omega)
    refine e.symm.trans (Finset.sum_congr rfl ?_)
    intro f t
    obtain ⟨v,h⟩ := Finset.mem_filter.mp t
    obtain ⟨q,w⟩ := light_pair z m r v h
    exact long_cost h.2 (dark_end h) q w (proper_diff (p f v) z.arc.mid)

lemma ratio_numbers {s d n : ℕ} (p : (n : ℚ) = s * 18 + d * 6)
    (q : (n : ℚ) = s * (-30) + d * 30) : n = 30 * s ∧ d = 2 * s := by
  have x : (n : ℚ) = 30 * s := by linarith
  have y : (d : ℚ) = 2 * s := by linarith
  exact ⟨by exact_mod_cast x,by exact_mod_cast y⟩

theorem sealed_ratio (z : Pent R a c d b i) (m : Flexible (allEdges R) T)
    (p : ∀ f ∈ T, Kempe.Proper R f) (r : ∀ g ∈ T, usesAll a c d b i g) :
    T.card = 30 * sCount R T a b ∧ dCount R T a b = 2 * sCount R T a b := by
  obtain ⟨x,y⟩ := two_costs z m p r
  exact ratio_numbers x y

def balanced (R : V → V → Prop) (T : Tables V) (a b : V) :=
  T.card = 30 * sCount R T a b ∧ dCount R T a b = 2 * sCount R T a b

/-- A discrepancy for just one of the five cuts forces an exit from the given row. -/
theorem exit_of_imbalance (z : Pent R a c d b i) (p : Kempe.Proper R f)
    (e : ¬ balanced R (orbitFrom R f) a b) :
    ∃ g, connect (swapStep R) f g ∧ Kempe.Proper R g ∧ ¬usesAll a c d b i g := by
  by_contra h
  have v : ∀ g ∈ orbitFrom R f, Kempe.Proper R g :=
    fun _ t => keeps_proper (Finset.mem_filter.mp t).2 p
  apply e
  apply sealed_ratio z (orbit_flexible R f) v
  intro g t
  by_contra q
  exact h ⟨g,(Finset.mem_filter.mp t).2,v g t,q⟩

end Spin

end Xinghan.Plane
