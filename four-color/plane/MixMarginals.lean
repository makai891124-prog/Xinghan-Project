import MixJoint

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D V I J : Type} {x y : D} {i j : V} {S T : Set V}
variable {w u v : D → ℚ} {M N : D → Bool} {a b c : ℚ}


variable {P : D → Prop} {p : I → ℚ} {q : J → ℚ} {A : I → D → ℚ} {B : J → D → ℚ}
variable {k : I} {l : J} [Fintype D] [Fintype I] [Fintype J]


lemma joint_row (t : Table P w p A) (r : Table P w q B) (k : I) :
    (∑ l, joint P w p q A B k l) = p k := by
  by_cases d : p k = 0
  · simp [joint,d]
  obtain ⟨x,h,s⟩ := t.single k d
  simp only [joint_pick h,div_eq_mul_inv]
  rw [←Finset.sum_mul,←Finset.mul_sum,r.mean x h.mem,←div_eq_mul_inv]
  exact mul_div_cancel_right₀ _ s.ne'

lemma joint_col (t : Table P w p A) (r : Table P w q B) (l : J) :
    (∑ k, joint P w p q A B k l) = q l := by
  calc
    _ = ∑ k, joint P w q p B A l k := Finset.sum_congr rfl (fun _ _ => joint_swap _ _)
    _ = _ := joint_row r t l

variable {L : Network D V}

omit [Fintype J] in
lemma left_table (m : Ensemble (shrink L S) (clip L S w) I p A) :
    Table (L.out S) w p A := by
  refine ⟨m.nn,?_,?_⟩
  · intro k d
    obtain ⟨x,h⟩ := one_reverse (m.valid k d)
    have g := m.uses d x (by rw [h.full];exact one_ne_zero)
    rw [clip_in h.mem.1] at g
    exact ⟨x,h,g⟩
  intro x f
  rw [m.mean,clip_in f.1]

omit [Fintype I] in
lemma right_table (m : Ensemble (shrink L Sᶜ) (clip L Sᶜ w) J q B) :
    Table (L.out S) w q B := by
  refine ⟨m.nn,?_,?_⟩
  · intro l d
    have g := one_cross (m.valid l d)
    rw [compl_compl] at g
    obtain ⟨x,h⟩ := g
    have t := m.uses d x (by rw [h.full];exact one_ne_zero)
    rw [clip_to (show L.dst x ∈ Sᶜ from h.mem.2)] at t
    exact ⟨x,h,t⟩
  intro x f
  rw [m.mean,clip_to (show L.dst x ∈ Sᶜ from f.2)]

end Marginal

end Xinghan.Plane
