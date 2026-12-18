import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

namespace Ninth.Preview

/-- Arbitrary announcements. Indices with a common announcement must be close. -/
def Narrow (n s d : ℕ) : Prop :=
  ∃ f : Fin (n+1) → Fin s, ∀ i j, f i = f j → i.val ≤ j.val + d

theorem narrow_iff (n s d : ℕ) : Narrow n s d ↔ n < s * (d+1) := by
  constructor
  · rintro ⟨f,h⟩
    by_contra! he
    let g : Fin (s+1) → Fin (n+1) := fun i => ⟨i.val * (d+1),
      Nat.lt_succ_of_le ((Nat.mul_le_mul_right (d+1) (Nat.le_of_lt_succ i.isLt)).trans he)⟩
    have hle (i j : Fin (s+1)) (e : f (g i) = f (g j)) : i ≤ j := by
      by_contra! hh
      have b := h _ _ e
      change i.val * (d+1) ≤ j.val * (d+1) + d at b
      have c := Nat.mul_le_mul_right (d+1) (show j.val + 1 ≤ i.val from hh)
      rw [Nat.add_mul,one_mul] at c
      omega
    have hin : Function.Injective (f ∘ g) := fun i j e => le_antisymm (hle i j e) (hle j i e.symm)
    simpa using Fintype.card_le_of_injective _ hin
  · intro h
    refine ⟨fun i => ⟨i.val / (d+1),(Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)⟩,?_⟩
    intro i j e
    have e' : i.val / (d+1) = j.val / (d+1) := congrArg Fin.val e
    have a := Nat.div_add_mod i.val (d+1)
    have b := Nat.div_add_mod j.val (d+1)
    rw [e'] at a
    have := Nat.mod_lt i.val (show 0 < d+1 by omega)
    omega

theorem square_optimum (n s d : ℕ) (hs : 0 < s) : Narrow n s d ↔ n / s ≤ d := by
  rw [narrow_iff, Nat.mul_comm s, ← Nat.div_lt_iff_lt_mul hs]
  omega

/-- A permitted price is hereditary under passing to subintervals. -/
def Cover (ok : ℕ → ℕ → Prop) (l n s : ℕ) : Prop :=
  ∃ F : Finset (ℕ × ℕ), F.card ≤ s ∧ (∀ r ∈ F, ok r.1 r.2) ∧
    ∀ i, l ≤ i → i ≤ n → ∃ r ∈ F, r.1 ≤ i ∧ i ≤ r.2

theorem greedy_step {ok : ℕ → ℕ → Prop} {l n s h : ℕ}
    (down : ∀ a b c d, ok a b → a ≤ c → c ≤ d → d ≤ b → ok c d)
    (hl : l ≤ h) (hn : h ≤ n) (hh : ok l h)
    (far : ∀ k, h < k → k ≤ n → ¬ok l k) :
    Cover ok l n (s+1) ↔ Cover ok (h+1) n s := by
  constructor
  · rintro ⟨F,hc,hf,ho⟩
    obtain ⟨q,hq,hql,hqr⟩ := ho l le_rfl (hl.trans hn)
    refine ⟨F.erase q,?_,fun r hr => hf r (Finset.mem_of_mem_erase hr),?_⟩
    · rw [Finset.card_erase_of_mem hq]
      omega
    intro i hi hin
    obtain ⟨r,hr,hrl,hrr⟩ := ho i (by omega) hin
    refine ⟨r,Finset.mem_erase.mpr ⟨?_,hr⟩,hrl,hrr⟩
    rintro rfl
    exact far i hi hin (down _ _ _ _ (hf r hq) hql (by omega) hrr)
  · rintro ⟨F,hc,hf,ho⟩
    refine ⟨insert (l,h) F,(Finset.card_insert_le ..).trans (by omega),?_,?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hmem
      · exact hh
      exact hf _ hmem
    intro i hi hin
    by_cases he : i ≤ h
    · exact ⟨(l,h),Finset.mem_insert_self ..,hi,he⟩
    obtain ⟨r,hr,hri,hir⟩ := ho i (by omega) hin
    exact ⟨r,Finset.mem_insert_of_mem hr,hri,hir⟩

theorem triangle_down (A B n K : ℕ) (ha : 1 ≤ A) (hb : 1 ≤ B)
    (a b c d : ℕ) (ok : A^b * B^(n-a) ≤ K) (hac : a ≤ c) (_ : c ≤ d) (hdb : d ≤ b) :
    A^d * B^(n-c) ≤ K := by
  apply le_trans _ ok
  exact Nat.mul_le_mul (Nat.pow_le_pow_right ha hdb) (Nat.pow_le_pow_right hb (by omega))

end Ninth.Preview
