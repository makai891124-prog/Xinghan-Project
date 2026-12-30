import EliminateBits

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {B F : I → Bool}

def firstOnly (P : I → I → Prop) (B : I → Bool) := ∀ i, shuts P i → B i = false

def spreadBit (P : I → I → Prop) (B : I → Bool) (i : I) :=
  decide (∃ j, P j i ∧ ¬shuts P j ∧ B j = true)

def trimBit (P : I → I → Prop) (B : I → Bool) (i : I) :=
  if shuts P i then false else B i

lemma spread_fixed (z : DiskOrder P) (B : I → Bool) : firstFixed P (spreadBit P B) := by
  intro i j h
  have g {i j : I} (e : P i j) :
      (∃ k, P k i ∧ ¬shuts P k ∧ B k = true) → ∃ k, P k j ∧ ¬shuts P k ∧ B k = true :=
    fun ⟨k,r,s⟩ => ⟨k,z.eqv.trans r e,s⟩
  unfold spreadBit
  simp only [decide_eq_decide]
  exact ⟨g h,g (z.eqv.symm h)⟩

omit [Fintype I] in
lemma trim_only (P : I → I → Prop) (B : I → Bool) : firstOnly P (trimBit P B) :=
  fun _ h => ite_eq_left h

lemma trim_spread (z : DiskOrder P) (p : firstOnly P B) :
    trimBit P (spreadBit P B) = B := by
  funext i
  unfold trimBit spreadBit
  by_cases h : shuts P i
  · rw [ite_eq_left h,p i h]
  · have e : (∃ j, P j i ∧ ¬shuts P j ∧ B j = true) ↔ B i = true := by
      constructor
      · rintro ⟨j,r,s,v⟩
        exact no_past_eq z r s h ▸ v
      · exact fun b => ⟨_,z.eqv.refl _,h,b⟩
    simp [h,e]

lemma spread_trim (z : DiskOrder P) (p : firstFixed P B) :
    spreadBit P (trimBit P B) = B := by
  funext i
  let S := Finset.univ.filter (P i)
  have m : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z.eqv.refl _⟩⟩
  have e := (Finset.mem_filter.mp (Finset.min'_mem _ m)).2
  have n : ¬ shuts P (S.min' m) := by
    rintro ⟨k,t,q⟩
    exact not_lt_of_ge (Finset.min'_le _ _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,z.eqv.trans e (z.eqv.symm q)⟩)) t
  have r : (∃ j, P j i ∧ ¬shuts P j ∧ trimBit P B j = true) ↔ B i = true := by
    constructor
    · rintro ⟨j,s,t,v⟩
      rwa [trimBit,ite_eq_right t,p s] at v
    · exact fun b => ⟨_,z.eqv.symm e,n,by rw [trimBit,ite_eq_right n,← p e,b]⟩
  simp [spreadBit,r]

def signatureWeight (B F : I → Bool) := ∏ i, localFactor B F i

theorem turn_sum (z : DiskOrder P) :
    (∑ B : I → Bool, signatureWeight B (passed z B)) =
      ∑ b : I → Bool, if firstFixed P b then (1 : ℤ) else 0 := by
  rw [show (∑ B : I → Bool, signatureWeight B (passed z B)) = _ from peel_all z Finset.univ]
  have r (B : I → Bool) :
      (∏ i, atFirst P B i) = if firstOnly P B then 1 else 0 := by
    by_cases h : firstOnly P B
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun i _ => ite_eq_right
        (fun t => Bool.false_ne_true ((h i t.1).symm.trans t.2))
    · have e : ∃ i, shuts P i ∧ B i = true := by
        by_contra no
        apply h
        intro i s
        cases q : B i with
        | false => rfl
        | true => exact False.elim (no ⟨i,s,q⟩)
      obtain ⟨i,t⟩ := e
      rw [ite_eq_right h]
      exact Finset.prod_eq_zero_iff.mpr ⟨i,Finset.mem_univ _,ite_eq_left t⟩
  unfold profileSum
  simp only [r,Finset.sum_boole]
  congr 1
  apply Finset.card_nbij' (spreadBit P) (trimBit P)
  · exact fun B _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,spread_fixed z B⟩
  · exact fun B _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,trim_only P B⟩
  · exact fun _ h => trim_spread z (Finset.mem_filter.mp h).2
  · exact fun _ h => spread_trim z (Finset.mem_filter.mp h).2

end Xinghan.Plane
