import RatioOverlap
import UnitGap
import DisjointBudget

open Finset
namespace Xinghan.Dilate

variable {n : ℕ} [NeZero n]

def weakSet (P R : Finset (G n)) :=
  univ.filter fun a => 2*n.totient*hits P R a ≤ P.card * R.card

def weak (P R S : Finset (G n)) (T : ℕ) (a : G n) :=
  T ≤ (shift a S ∩ weakSet P R).card

theorem many_weak {P R S H : Finset (G n)} {D V K T : ℕ} {M : ℝ}
    (hp : bounded P M) (hr : R.Nonempty)
    (hS : roughBox S D K) (hv : 0 < V) (hk : 0 < K) (hn : 2*(V*D) < n)
    (hc : 2*H.card * max ((D/V+1)^2) (D/K+1) ≤ T)
    (hw : ∀ a ∈ H, weak P R S T a) :
    (P.card:ℝ)^2 * R.card * (H.card * (T:ℝ)) ≤ 8*M^2*(n.totient:ℝ)^2 := by
  let B := weakSet P R
  have h := trim H (fun a => shift a S ∩ B) B T _ hc
    (fun _ _ => inter_subset_right) hw (by
      intro a _ b _ e
      exact (card_le_card (inter_subset_inter inter_subset_left inter_subset_left)).trans
        (shift_bound hv hk hn hS e))
  have h' : (H.card:ℝ)*T ≤ 2*(B.card:ℝ) := by exact_mod_cast h
  have v := thin_cost P R B hp hr (fun _ ha => (mem_filter.mp ha).2)
  linarith only [v,mul_le_mul_of_nonneg_left h'
    (show 0 ≤ (P.card:ℝ)^2 * R.card by positivity)]

/-- Any prescribed family of enough directions contains a good one.
No averaging over different moduli. The bound on nonprincipal characters
is an explicit premise, not an invocation of a global GRH axiom. -/
theorem exceptional {P R S : Finset (G n)} {D V K T m : ℕ} {M : ℝ}
    (hp : bounded P M) (hr : R.Nonempty)
    (hS : roughBox S D K) (hv : 0 < V) (hk : 0 < K) (hn : 2*(V*D) < n)
    (hc : 2*m * max ((D/V+1)^2) (D/K+1) ≤ T)
    (ht : 8*M^2*(n.totient:ℝ)^2 < (P.card:ℝ)^2 * R.card * (m * (T:ℝ))) :
    ∃ E : Finset (G n), E.card < m ∧ ∀ a ∉ E, ¬ weak P R S T a := by
  classical
  let E := univ.filter (weak P R S T)
  refine ⟨E,?_,fun a he ha => he (mem_filter.mpr ⟨mem_univ _,ha⟩)⟩
  by_contra! h
  obtain ⟨H,hH,hm⟩ := exists_subset_card_eq h
  subst m
  exact ht.not_ge (many_weak hp hr hS hv hk hn hc fun a ha => (mem_filter.mp (hH ha)).2)

end Xinghan.Dilate
