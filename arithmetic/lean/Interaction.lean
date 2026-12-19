import Concurrent

namespace Xinghan.Interaction
open Finset Xinghan.Concurrent
set_option maxHeartbeats 1000000

inductive PolyHeads (Q : ℕ) : ℕ → (ℕ → ℝ) → Prop where
  | base (f : ℕ → ℝ) (h : Heads Q f) : PolyHeads Q 1 f
  | scalar (c : ℝ) : PolyHeads Q 0 (fun _ => c)
  | add (d : ℕ) (f g : ℕ → ℝ) (hf : PolyHeads Q d f) (hg : PolyHeads Q d g) :
      PolyHeads Q d (fun x => f x + g x)
  | times (d e : ℕ) (f g : ℕ → ℝ) (hf : PolyHeads Q d f) (hg : PolyHeads Q e g) :
      PolyHeads Q (d+e) (fun x => f x * g x)
  | lift (d e : ℕ) (f : ℕ → ℝ) (h : d ≤ e) (hf : PolyHeads Q d f) : PolyHeads Q e f

theorem collapse {Q d : ℕ} {f : ℕ → ℝ} (hq : 1 ≤ Q) (hf : PolyHeads Q d f) :
    Heads (Q^d) f := by
  induction hf with
  | base g hg => simpa using hg
  | scalar c => exact Heads.basic 1 (by decide) (by simp) _ (by intros; rfl)
  | add a u v _ _ hu hv => exact Heads.add _ _ hu hv
  | times a b u v _ _ hu hv =>
    rw [pow_add]
    exact Concurrent.times hu hv
  | lift a b u h _ ih => exact weaken (Nat.pow_le_pow_right hq h) ih

theorem recovery (P : Finset ℕ) (x i : ℕ) :
    (∀ q ∈ P, Nat.ModEq q x i) ↔ Nat.ModEq (P.lcm id) x i := by
  induction P using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert q S h ih =>
    rw [Finset.forall_mem_insert,ih,lcm_insert]
    exact Nat.modEq_and_modEq_iff_modEq_lcm

noncomputable def detector (i q x : ℕ) : ℝ := if x % q = i % q then 1 else 0

theorem table (P : Finset ℕ) (Q i : ℕ) (ok : ∀ q ∈ P, 0 < q ∧ q ≤ Q) :
    PolyHeads Q P.card (fun x => ∏ q ∈ P, detector i q x) := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [card_empty,prod_empty]
    exact PolyHeads.scalar 1
  | @insert q S h ih =>
    obtain ⟨hp,hb⟩ := ok q (mem_insert_self q S)
    have a : Heads Q (detector i q) := by
      refine Heads.basic q hp hb _ ?_
      intro x y e
      unfold detector
      rw [show x%q=y%q from e]
    simp only [prod_insert h,card_insert_of_notMem h]
    rw [add_comm]
    exact PolyHeads.times _ _ _ _ (PolyHeads.base _ a)
      (ih (fun j hj => ok j (mem_insert_of_mem hj)))

theorem hits (P : Finset ℕ) (x i : ℕ) (hx : x < P.lcm id) (hi : i < P.lcm id) :
    (∏ q ∈ P, detector i q x) = if x = i then 1 else 0 := by
  split
  · rename_i eq
    simp [eq,detector]
  · rename_i hn
    have fail : ¬∀ q ∈ P, Nat.ModEq q x i := by
      rw [recovery]
      unfold Nat.ModEq
      rwa [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hi]
    push Not at fail
    obtain ⟨q,hq,hf⟩ := fail
    exact prod_eq_zero hq (by simp [detector,show x%q ≠ i%q from hf])

theorem exact_decoder (P : Finset ℕ) (Q N : ℕ) (ok : ∀ q ∈ P, 0 < q ∧ q ≤ Q)
    (hn : N ≤ P.lcm id) (T : ℕ → ℝ) :
    ∃ f, PolyHeads Q P.card f ∧ ∀ x < N, f x = T x := by
  let F := fun (s : Finset ℕ) (x : ℕ) => ∑ i ∈ s, T i * ∏ q ∈ P, detector i q x
  have H (s : Finset ℕ) : PolyHeads Q P.card (F s) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [F,sum_empty]
      exact PolyHeads.lift 0 _ _ (Nat.zero_le _) (PolyHeads.scalar 0)
    | @insert i s h ih =>
      have b := PolyHeads.times _ _ _ _ (PolyHeads.scalar (T i)) (table P Q i ok)
      rw [zero_add] at b
      simp only [F,sum_insert h]
      exact PolyHeads.add _ _ _ b ih
  refine ⟨F (range N),H _,?_⟩
  intro x hx
  unfold F
  rw [sum_eq_single_of_mem x (mem_range.mpr hx)]
  · rw [hits P x x (hx.trans_le hn) (hx.trans_le hn)]
    simp
  · intro i hi e
    rw [hits P x i (hx.trans_le hn) ((mem_range.mp hi).trans_le hn)]
    simp [Ne.symm e]

end Xinghan.Interaction
