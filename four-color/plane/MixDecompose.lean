import MixGlue

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Marginal

variable {D V I J : Type} {x y : D} {i j : V} {S T : Set V}
variable {w u v : D → ℚ} {M N : D → Bool} {a b c : ℚ}

variable {L : Network D V}
variable [Fintype D]


theorem combine (a : Mixed (shrink L S) (clip L S w))
    (b : Mixed (shrink L Sᶜ) (clip L Sᶜ w)) : Mixed L w := by
  obtain ⟨I,fi,p,A,a⟩ := a
  obtain ⟨J,fj,q,B,b⟩ := b
  have t := left_table a
  have r := right_table b
  let z := joint (L.out S) w p q A B
  refine ⟨I × J,inferInstance,fun m => z m.1 m.2,fun m => glue L S (A m.1) (B m.2),?_,?_,?_,?_⟩
  · exact fun m => joint_nn t r m.1 m.2
  · rw [Fintype.sum_prod_type]
    simp only [z,joint_row t r,a.norm]
  · rintro ⟨k,l⟩ d
    exact glued_integral (a.valid k (joint_live d).1) (b.valid l (joint_live d).2)
      (fun x => joint_same t r d)
  intro x
  by_cases h : L.src x ∈ S
  · rw [Fintype.sum_prod_type]
    simp only [glue,h,ite_true,z,←Finset.sum_mul,joint_row t r,a.mean,clip_in h]
  rw [Fintype.sum_prod_type_right]
  simp only [glue,h,ite_false,z,←Finset.sum_mul,joint_col t r,b.mean,
    clip_in (show L.src x ∈ Sᶜ from h)]

variable [Fintype V]

/-- Rational perfect matching polytope, with edge slots retained under contraction. -/
theorem decompose (p : Feasible L w) : Mixed L w := by
  suffices ∀ k : ℕ, ∀ (W : Type) [Fintype W] (K : Network D W) (u : D → ℚ),
      Fintype.card W ≤ k → Feasible K u → Mixed K u from this _ V L w le_rfl p
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro W inst K u b g
    apply from_tight g
    rintro v t ⟨S,o,e⟩
    have back (T : Set W) (r : Proper T) (z : cut K v T = 1) :
        Mixed (shrink K T) (clip K T v) :=
      ih _ (lt_of_lt_of_le (reduced r) b) _ _ _ le_rfl (contract t r z)
    exact combine (back S o e) (back Sᶜ (o.other t) ((cut_compl t.toUnitLoad S).trans e))
