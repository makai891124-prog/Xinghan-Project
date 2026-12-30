import MixStep

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D V I J : Type} {x y : D} {i j : V} {S T : Set V}
variable {w u v : D → ℚ} {M N : D → Bool} {a b c : ℚ}

variable {L : Network D V}
variable [Fintype D]


def remainder (w u : D → ℚ) (a : ℚ) (x : D) : ℚ :=
  (w x - a * u x) / (1 - a)

lemma Step.split_eq (t : Step L w u a) (x : D) :
    (1 - a) * remainder w u a x = w x - a * u x :=
  mul_div_cancel₀ _ (sub_pos.mpr t.lt).ne'

lemma Step.blend (t : Step L w u a) (x : D) :
    w x = a * u x + (1 - a) * remainder w u a x := by
  rw [t.split_eq]
  ring

lemma Step.totals (t : Step L w u a) (P : D → Prop) [DecidablePred P] :
    (1 - a) * (∑ x, if P x then remainder w u a x else 0) =
      (∑ x, if P x then w x else 0) - a * (∑ x, if P x then u x else 0) := by
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases d : P x
  · simp only [d,ite_true,t.split_eq]
  simp [d]

lemma Step.loads (t : Step L w u a) (p : UnitLoad L w) (q : UnitLoad L u) :
    UnitLoad L (remainder w u a) := by
  constructor
  · intro x
    exact div_nonneg (sub_nonneg.mpr (t.safe _)) (sub_nonneg.mpr t.lt.le)
  · intro x
    rw [remainder,p.symm,q.symm]
    rfl
  · intro x e
    simp [remainder,p.loop x e,q.loop x e]
  intro i
  apply mul_left_cancel₀ (sub_pos.mpr t.lt).ne'
  have k : (1-a)*mass L (remainder w u a) i = mass L w i - a*mass L u i :=
    t.totals (fun x => L.src x = i)
  rw [k,p.vertex,q.vertex,mul_one,mul_one]

lemma Step.edge_cut (t : Step L w u a) (S : Set V) :
    (1-a)*cut L (remainder w u a) S = cut L w S - a*cut L u S :=
  t.totals (L.out S)

variable [Fintype V]

theorem Step.feasible (t : Step L w u a) (p : Feasible L w) (q : UnitLoad L u) :
    Feasible L (remainder w u a) := by
  have k := t.loads p.toUnitLoad q
  refine ⟨k,?_⟩
  intro S o
  by_cases d : Proper S
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr t.lt)
    rw [t.edge_cut]
    linarith only [t.room S d]
  exact le_of_eq (outside k p.even o d).symm

end Marginal

end Xinghan.Plane
