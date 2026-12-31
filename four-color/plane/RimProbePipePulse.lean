import RimProbePipeSame

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

/-- The zero edge of a balanced integer stream at each trivalent site. -/
def quietEdge (f : D → ℤ) (e : D) : Bool := decide (f e = 0)

theorem divergence.flag (h : G.Cubic) (f : D → ℤ) (e : D) :
    divergence G f (sourceAt G e) = f e + f (G.node e) + f (G.node (G.node e)) := by
  have a := at_site G (sourceAt G e)
  have p : atSite G (sourceAt G e) ∈
      Finset.univ.filter (fun y => Xinghan.Plane.site G y = Xinghan.Plane.site G e) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩
  rw [cubic_flags h] at p
  simp only [Finset.mem_insert,Finset.mem_singleton] at p
  unfold divergence
  rcases p with z|z|z <;> rw [z] <;> simp only [G.cubic_eq h] <;> ring

lemma quietEdge.sum {a b c : ℤ} {u : Bool}
    (a₁ : -1 ≤ a) (a₂ : a ≤ 1) (b₁ : -1 ≤ b) (b₂ : b ≤ 1)
    (c₁ : -1 ≤ c) (c₂ : c ≤ 1)
    (t : a+b+c = 2 * poleWeight u) :
    oneOf (decide (a = 0)) (decide (b = 0)) (decide (c = 0)) ∧
      (a = 0 ∨ a = poleWeight u) := by
  simp only [oneOf,decide_eq_true_eq,decide_eq_false_iff_not]
  cases u <;> simp [poleWeight] at * <;> omega

end Frontier

end Xinghan.Plane
