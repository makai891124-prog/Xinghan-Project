import TreeRead

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Canopy

open Shape
variable {l r T U : Shape} {a b c : Digit}

/-- The elementary rule with no matrix assumptions. Both children
    must have distinct labels, and the parent is the third label. -/
inductive Run : Shape → List Digit → Digit → Prop where
  | tip (u : Digit) : Run leaf [u] u
  | join {l r : Shape} {p q : List Digit} {x y : Digit} :
      Run l p x → Run r q y → x ≠ y → Run (fork l r) (p ++ q) (-x-y)

lemma run_rule : ∀ u v : Digit, v ≠ 0 → u+v ≠ u-v ∧ -(u+v)-(u-v) = u := by decide
lemma gate_distinct : ∀ u v : Digit, u ≠ v →
    u-(-u-v) ≠ 0 ∧ (-u-v)+(u-(-u-v)) = u ∧ (-u-v)-(u-(-u-v)) = v := by decide

lemma run_labels (T : Shape) (x : Field T) (h : alive x) (a : Digit) :
    Run T (labels T x a) a := by
  induction T generalizing a with
  | leaf => exact .tip a
  | fork l r il ir =>
    obtain ⟨f,c,g⟩ := (alive_iff x).mp h
    obtain ⟨n,k⟩ := run_rule a _ c
    have e := Run.join (il _ f (a + pivot x)) (ir _ g (a - pivot x)) n
    rw [k] at e
    exact e

theorem run_iff {w : List Digit} :
    Run T w a ↔ ∃ x : Field T, alive x ∧ labels T x a = w := by
  constructor
  · intro g
    induction g with
    | tip u => exact ⟨0,fun j => Empty.elim j,rfl⟩
    | @join l r p q x y _ _ n i j =>
      obtain ⟨f,t,e⟩ := i
      obtain ⟨g,h,d⟩ := j
      obtain ⟨z,k,u⟩ := gate_distinct _ _ n
      refine ⟨put f (x - (-x-y)) g,(alive_iff _).mpr ⟨t,z,h⟩,?_⟩
      rw [labels,lhs_put,pivot_put,rhs_put,k,u,e,d]
  rintro ⟨x,h,rfl⟩
  exact run_labels _ _ h _

lemma parses_run {w : List Digit} : parses T w ↔ ∃ a, Run T w a := by
  simp only [parses,run_iff]
  constructor
  · rintro ⟨x,h,a,e⟩
    exact ⟨a,x,h,e⟩
  rintro ⟨a,x,h,e⟩
  exact ⟨x,h,a,e⟩

end Canopy

end Xinghan.Plane
