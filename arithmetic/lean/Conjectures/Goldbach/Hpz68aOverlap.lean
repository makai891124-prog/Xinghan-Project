import Mathlib

private lemma overlap_modEq_prod (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (a b : ℕ) :
    (∀ p ∈ P, a ≡ b [MOD p]) → a ≡ b [MOD ∏ p ∈ P, p] := by
  classical
  induction P using Finset.induction_on with
  | empty =>
      intro _
      show a % 1 = b % 1
      rw [Nat.mod_one, Nat.mod_one]
  | insert p T hpT ih =>
      intro h
      rw [Finset.prod_insert hpT]
      have hp : Nat.Prime p := hP p (Finset.mem_insert_self p T)
      have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        have hq' : Nat.Prime q := hT q hq
        rw [hp.coprime_iff_not_dvd]
        intro hdvd
        rcases hq'.eq_one_or_self_of_dvd p hdvd with h1 | h2
        · have := hp.two_le
          omega
        · exact hpT (h2 ▸ hq)
      rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
      exact ⟨h p (Finset.mem_insert_self p T),
        ih hT (fun q hq => h q (Finset.mem_insert_of_mem hq))⟩

theorem Conjectures.Goldbach.Hpz68aOverlap : (by
  classical
  exact
    ∀ (P A B : Finset ℕ) (r s : ℕ → ℕ), (∀ p ∈ P, Nat.Prime p) →
      A ⊆ P → B ⊆ P →
      let I := Finset.range (∏ p ∈ P, p)
      let E := fun (T : Finset ℕ) (a : ℕ → ℕ) => I.filter (fun x => ∀ p ∈ T, x % p = a p % p)
      (E A r ∩ E B s).card =
        if ∀ p ∈ A ∩ B, r p % p = s p % p then ∏ p ∈ P \ (A ∪ B), p else 0) := by
  classical
  intro P A B r s hP hA hB
  dsimp only
  set W : ℕ := ∏ p ∈ P, p with hW
  set M : ℕ := ∏ p ∈ P \ (A ∪ B), p with hM
  let X : Finset ℕ := (Finset.range W).filter (fun x =>
    (∀ p ∈ A, x % p = r p % p) ∧ (∀ p ∈ B, x % p = s p % p))
  have hXeq : X = (Finset.range W).filter (fun x => ∀ p ∈ A, x % p = r p % p) ∩
      (Finset.range W).filter (fun x => ∀ p ∈ B, x % p = s p % p) := by
    ext x
    simp only [X, Finset.mem_filter, Finset.mem_inter, Finset.mem_range]
    tauto
  rw [← hXeq]
  have hMpos : 0 < M := by
    rw [hM]
    exact Finset.prod_pos (fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).pos)
  by_cases hcompat : ∀ p ∈ A ∩ B, r p % p = s p % p
  · rw [if_pos hcompat]
    rw [show M = (Finset.range M).card by simp]
    apply Finset.card_nbij (fun x : ℕ => x % M)
    · intro x hx
      change x % M ∈ Finset.range M
      exact Finset.mem_range.mpr (Nat.mod_lt x hMpos)
    · intro x1 hx1 x2 hx2 hmod
      simp only at hmod
      change x1 ∈ X at hx1
      change x2 ∈ X at hx2
      simp only [X, Finset.mem_filter, Finset.mem_range] at hx1 hx2
      obtain ⟨hx1W, hx1A, hx1B⟩ := hx1
      obtain ⟨hx2W, hx2A, hx2B⟩ := hx2
      have halleq : ∀ p ∈ P, x1 ≡ x2 [MOD p] := by
        intro p hpP
        by_cases hpA : p ∈ A
        · have h1 : x1 % p = r p % p := hx1A p hpA
          have h2 : x2 % p = r p % p := hx2A p hpA
          show x1 % p = x2 % p
          rw [h1, h2]
        · by_cases hpB : p ∈ B
          · have h1 : x1 % p = s p % p := hx1B p hpB
            have h2 : x2 % p = s p % p := hx2B p hpB
            show x1 % p = x2 % p
            rw [h1, h2]
          · have hpM : p ∣ M := by
              rw [hM]
              exact Finset.dvd_prod_of_mem (fun q => q)
                (Finset.mem_sdiff.mpr ⟨hpP, by simp [hpA, hpB]⟩)
            have h1' : x1 % M ≡ x1 [MOD p] :=
              Nat.ModEq.of_dvd hpM (Nat.mod_modEq x1 M)
            have h2' : x2 % M ≡ x2 [MOD p] :=
              Nat.ModEq.of_dvd hpM (Nat.mod_modEq x2 M)
            have hcalc : x1 % p = x2 % p := by
              calc x1 % p = (x1 % M) % p := h1'.symm
                _ = (x2 % M) % p := by rw [hmod]
                _ = x2 % p := h2'
            exact hcalc
      have hWmod : x1 ≡ x2 [MOD W] := by
        rw [hW]
        exact overlap_modEq_prod P hP x1 x2 halleq
      have hmod' : x1 % W = x2 % W := hWmod
      rw [Nat.mod_eq_of_lt hx1W, Nat.mod_eq_of_lt hx2W] at hmod'
      exact hmod'
    · intro y hy
      change y ∈ Finset.range M at hy
      simp only [Finset.mem_range] at hy
      let a : ℕ → ℕ := fun p => if p ∈ A then r p else if p ∈ B then s p else y
      have hsne : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).pos.ne'
      have hpair : (P : Set ℕ).Pairwise (Function.onFun Nat.Coprime (fun p : ℕ => p)) := by
        intro p hpP q hqP hne
        have hp : Nat.Prime p := hP p hpP
        have hq : Nat.Prime q := hP q hqP
        change Nat.Coprime p q
        rw [hp.coprime_iff_not_dvd]
        intro hdvd
        rcases hq.eq_one_or_self_of_dvd p hdvd with h1 | h2
        · have := hp.two_le
          omega
        · exact hne h2
      let k := Nat.chineseRemainderOfFinset a (fun p : ℕ => p) P hsne hpair
      have hkW : k.val < W := by
        rw [hW]
        exact Nat.chineseRemainderOfFinset_lt_prod a (fun p : ℕ => p) hsne hpair
      have hkA : ∀ p ∈ A, k.val % p = r p % p := by
        intro p hpA
        have hpP : p ∈ P := hA hpA
        have hres : k.val % p = a p % p := k.property p hpP
        have ha : a p = r p := by simp [a, hpA]
        rw [hres, ha]
      have hkB : ∀ p ∈ B, k.val % p = s p % p := by
        intro p hpB
        have hpP : p ∈ P := hB hpB
        have hres : k.val % p = a p % p := k.property p hpP
        by_cases hpA : p ∈ A
        · have hkAr : k.val % p = r p % p := hkA p hpA
          rw [hkAr, hcompat p (Finset.mem_inter.mpr ⟨hpA, hpB⟩)]
        · have ha : a p = s p := by simp [a, hpA, hpB]
          rw [hres, ha]
      have hkM : k.val % M = y := by
        have hall : ∀ p ∈ P \ (A ∪ B), k.val ≡ y [MOD p] := by
          intro p hp
          have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
          have hpnot : p ∉ A ∪ B := (Finset.mem_sdiff.mp hp).2
          have hpnotA : p ∉ A := fun h => hpnot (Finset.mem_union_left B h)
          have hpnotB : p ∉ B := fun h => hpnot (Finset.mem_union_right A h)
          have hres : k.val % p = a p % p := k.property p hpP
          have ha : a p = y := by simp [a, hpnotA, hpnotB]
          show k.val % p = y % p
          rw [hres, ha]
        have hmod := overlap_modEq_prod (P \ (A ∪ B))
          (fun p hp => hP p (Finset.mem_sdiff.mp hp).1) k.val y hall
        have hmodM : k.val % M = y % M := by
          rw [hM]
          exact hmod
        rw [Nat.mod_eq_of_lt hy] at hmodM
        exact hmodM
      refine ⟨k.val, ?_, ?_⟩
      · change k.val ∈ X
        simp only [X, Finset.mem_filter, Finset.mem_range]
        exact ⟨hkW, hkA, hkB⟩
      · show k.val % M = y
        exact hkM
  · rw [if_neg hcompat]
    have hempty : X = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      simp only [X, Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨-, hxA, hxB⟩ := hx
      apply hcompat
      intro p hpAB
      have hpA : p ∈ A := (Finset.mem_inter.mp hpAB).1
      have hpB : p ∈ B := (Finset.mem_inter.mp hpAB).2
      calc r p % p = x % p := (hxA p hpA).symm
        _ = s p % p := hxB p hpB
    rw [hempty, Finset.card_empty]
