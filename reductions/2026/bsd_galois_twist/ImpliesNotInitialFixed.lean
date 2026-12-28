/-!
Copyright (c) 2026 Ma Kai (Xinghan Project). All rights reserved.
Released under the MIT License (see repository LICENSE).

Upstream problem statement and imported modules (`Conjectures.Bsd.*`) come from
`CGandGameEngineLearner/goldbach-proofs` (commit `426769413ca2b7218db639d74c98062f9b6ebcce`)
under the Apache License 2.0. Compiled with Lean 4.36.0.

Status: Complete conditional reduction (`T -> C`) with zero `sorry` and standard axioms only
(`[propext, Classical.choice, Quot.sound]`, see `axioms.txt`). Does NOT unconditionally prove
or refute `L-bsd-sha-ops-p643-rebuild-theory`.
-/

import Mathlib
import Conjectures.Bsd.ClosureShaOpsSweetspotV2
import Conjectures.Bsd.ShaAvImpossibleV1TapeTheory
import Conjectures.Bsd.ShaAvImpossibleV1FlagTheory
import Conjectures.Bsd.ShaAvImpossibleV1GlueToArena
import Conjectures.Bsd.ShaOpsP653CompactExact.Tape
import Conjectures.Bsd.ShaAvTapeP457SolProfHn.OpCrt
import Conjectures.Bsd.ShaAvTapeP457SolProfHn.LowBase
import Conjectures.Bsd.ShaAvTapeP457SolProfHn.GateProps
import Conjectures.Bsd.ShaAvJetsComplete.M09c2OpControl

/-!
Conditional refutation reduction (`T -> C`) for `L-bsd-sha-ops-p643-rebuild-theory`:
  `BlockRebuildTheoryFixed -> not BlockInitialTheoryFixed`

Root cause in frozen definitions:
- `ClosureShaAvImpossibleV1/I04OpFsAndFee.lean:148-149` defines `scriptBopIntegralAt`
  without twisting the place `v` by `br : Gal(D.K/Q)`.
- `ClosureShaOpsSweetspotV2/Defs.lean:140-142` defines `guardFixed` with the Galois
  twist `scriptHere D u br`.
- On `D = InvAux.DD` (`D.K = CyclotomicField 4 Q`), at any split unramified prime
  `q > 5` with conjugate places `u1 != u2` above `q`, a CRT family of `D4`-matrix-unit
  moves at `u1` has zero tape loss (`deg [m_n] X1 = 0`) yet forces unbounded negative
  slot credit at `u2` via the untwisted `Plate.Full.enf_maps` condition, contradicting
  `RebuildTheoryFixed.rebuild` and `fee_nonneg_fixed`.
-/

noncomputable section

namespace Conjectures.Bsd.ShaOpsP643RebuildTheory

open Filter Topology Classical
open Conjectures.Bsd.ShaAvCoarseV1 hiding FinPlace
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.WC
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaAvTapeP457SolProfHn
open Conjectures.Bsd.ShaAvJetsComplete
open Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux

/-! ## Section 1: D4 gates on bits 0..3 and shift homomorphism by 4 -/

private def rIdx : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 0
  | n => n

private def rIdxInv : ℕ → ℕ
  | 0 => 3
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | n => n

private def sIdx : ℕ → ℕ
  | 1 => 3
  | 3 => 1
  | n => n

private def rNatPerm : Equiv.Perm ℕ where
  toFun := rIdx
  invFun := rIdxInv
  left_inv n := by match n with | 0 | 1 | 2 | 3 | n + 4 => rfl
  right_inv n := by match n with | 0 | 1 | 2 | 3 | n + 4 => rfl

private def sNatPerm : Equiv.Perm ℕ where
  toFun := sIdx
  invFun := sIdx
  left_inv n := by match n with | 0 | 1 | 2 | 3 | n + 4 => rfl
  right_inv n := by match n with | 0 | 1 | 2 | 3 | n + 4 => rfl

private def permGate (π : Equiv.Perm ℕ) (I : Finset ℕ) (hI : ∀ i ∉ I, π i = i) : Gate where
  perm :=
    { toFun := fun w i => w (π.symm i)
      invFun := fun w i => w (π i)
      left_inv := fun w => funext fun i => by simp
      right_inv := fun w => funext fun i => by simp }
  finite := ⟨I, {
    out := fun w i hi => by
      have hs : π.symm i = i := by
        apply π.injective
        rw [π.apply_symm_apply, hI i hi]
      change w (π.symm i) = w i
      rw [hs]
    agree := fun x y hxy i hi => by
      change x (π.symm i) = y (π.symm i)
      apply hxy
      by_contra hnot
      have hs : π (π.symm i) = π.symm i := hI (π.symm i) hnot
      rw [π.apply_symm_apply] at hs
      exact hnot (hs ▸ hi) }⟩

private def bits4 : Finset ℕ := {0, 1, 2, 3}

private def gR : Gate := permGate rNatPerm bits4 (fun i hi => by
  match i with
  | 0 => simp [bits4] at hi
  | 1 => simp [bits4] at hi
  | 2 => simp [bits4] at hi
  | 3 => simp [bits4] at hi
  | n + 4 => rfl)

private def gS : Gate := permGate sNatPerm bits4 (fun i hi => by
  match i with
  | 0 => simp [bits4] at hi
  | 1 => simp [bits4] at hi
  | 2 => simp [bits4] at hi
  | 3 => simp [bits4] at hi
  | n + 4 => rfl)

private lemma gR_pow4 : gR ^ 4 = 1 := by
  apply Gate.ext; intro w; funext i
  change w (rNatPerm.symm (rNatPerm.symm (rNatPerm.symm (rNatPerm.symm i)))) = w i
  congr 1
  match i with | 0 | 1 | 2 | 3 | n + 4 => rfl

private lemma gS_sq : gS * gS = 1 := by
  apply Gate.ext; intro w; funext i
  change w (sNatPerm.symm (sNatPerm.symm i)) = w i
  congr 1
  match i with | 0 | 1 | 2 | 3 | n + 4 => rfl

private lemma gS_gR_gS : gS * gR * gS = gR * gR * gR := by
  apply Gate.ext; intro w; funext i
  change w (sNatPerm.symm (rNatPerm.symm (sNatPerm.symm i))) =
    w (rNatPerm.symm (rNatPerm.symm (rNatPerm.symm i)))
  congr 1
  match i with | 0 | 1 | 2 | 3 | n + 4 => rfl

private lemma gR2_sq : (gR * gR) * (gR * gR) = 1 := by
  apply Gate.ext; intro w; funext i
  change w (rNatPerm.symm (rNatPerm.symm (rNatPerm.symm (rNatPerm.symm i)))) = w i
  congr 1
  match i with | 0 | 1 | 2 | 3 | n + 4 => rfl

private lemma gR2_comm_gR : (gR * gR) * gR = gR * (gR * gR) := by group

private lemma gR2_comm_gS : (gR * gR) * gS = gS * (gR * gR) := by
  apply Gate.ext; intro w; funext i
  change w (sNatPerm.symm (rNatPerm.symm (rNatPerm.symm i))) =
    w (rNatPerm.symm (rNatPerm.symm (sNatPerm.symm i)))
  congr 1
  match i with | 0 | 1 | 2 | 3 | n + 4 => rfl

private lemma gR2_agree :
    ∀ x y : TapeBits, Agree ({0} : Finset ℕ) x y ↔ Agree ({2} : Finset ℕ) ((gR * gR) x) ((gR * gR) y) := by
  intro x y
  constructor
  · intro h i hi
    have hi2 : i = 2 := by simpa using hi
    subst hi2
    have h0 : x 0 = y 0 := h 0 (by simp)
    exact h0
  · intro h i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    exact h 2 (by simp)

private def shiftFn (g : Gate) (w : TapeBits) : TapeBits :=
  fun i => if i < 4 then w i else g (fun k => w (k + 4)) (i - 4)

private lemma shiftFn_mul (g h : Gate) (w : TapeBits) :
    shiftFn (g * h) w = shiftFn g (shiftFn h w) := by
  funext i
  by_cases hi : i < 4
  · simp [shiftFn, hi]
  · simp only [shiftFn, hi, ite_false]
    have hsub : (fun k => if k + 4 < 4 then w (k + 4) else h (fun j => w (j + 4)) (k + 4 - 4)) =
        h (fun j => w (j + 4)) := by
      funext k
      have hk : ¬ k + 4 < 4 := by omega
      simp [hk]
    rw [hsub]
    rfl

private lemma shiftFn_one (w : TapeBits) : shiftFn 1 w = w := by
  funext i
  by_cases hi : i < 4
  · simp [shiftFn, hi]
  · simp only [shiftFn, hi, ite_false]
    change w (i - 4 + 4) = w i
    congr 1; omega

private def add4Emb : ℕ ↪ ℕ := ⟨(· + 4), fun _ _ h => Nat.add_right_cancel h⟩

private lemma shiftFn_based (g : Gate) : ∃ I : Finset ℕ, Based (shiftFn g) I := by
  obtain ⟨J, hJ⟩ := g.finite
  refine ⟨J.map add4Emb, {
    out := fun w i hi => by
      by_cases h4 : i < 4
      · simp [shiftFn, h4]
      · simp only [shiftFn, h4, ite_false]
        have hsub : i - 4 + 4 = i := Nat.sub_add_cancel (Nat.le_of_not_lt h4)
        have hnot : i - 4 ∉ (J : Set ℕ) := by
          intro hmem
          apply hi
          exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨i - 4, Finset.mem_coe.mp hmem, hsub⟩)
        rw [hJ.out _ hnot]
        exact congrArg w hsub
    agree := fun x y hxy i hi => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hi)
      have hk4 : ¬ k + 4 < 4 := by omega
      change shiftFn g x (k + 4) = shiftFn g y (k + 4)
      simp only [shiftFn, hk4, ite_false, Nat.add_sub_cancel]
      apply hJ.agree _ k hk
      intro j hj
      exact hxy (j + 4) (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨j, Finset.mem_coe.mp hj, rfl⟩)) }⟩

private def shiftGate : Gate →* Gate where
  toFun g :=
    { perm :=
        { toFun := shiftFn g
          invFun := shiftFn g⁻¹
          left_inv := fun w => by rw [← shiftFn_mul, inv_mul_cancel, shiftFn_one]
          right_inv := fun w => by rw [← shiftFn_mul, mul_inv_cancel, shiftFn_one] }
      finite := shiftFn_based g }
  map_one' := Gate.ext shiftFn_one
  map_mul' g h := Gate.ext (shiftFn_mul g h)

private lemma shiftGate_inj : Function.Injective shiftGate := by
  intro g h e
  apply Gate.ext; intro w; funext k
  have hk := congrFun (congrArg (fun u : Gate => u (fun i => if i < 4 then false else w (i - 4))) e) (k + 4)
  simp only [shiftGate, MonoidHom.coe_mk, OneHom.coe_mk] at hk
  change shiftFn g (fun i => if i < 4 then false else w (i - 4)) (k + 4) =
    shiftFn h (fun i => if i < 4 then false else w (i - 4)) (k + 4) at hk
  have h4 : ¬ k + 4 < 4 := by omega
  simp only [shiftFn, h4, ite_false, Nat.add_sub_cancel] at hk
  exact hk

private lemma shiftGate_comm_perm (g : Gate) (π : Equiv.Perm ℕ)
    (hπ : ∀ i, ¬ i < 4 → π.symm i = i) :
    shiftGate g * permGate π bits4 (fun i hi => by
      have h4 : ¬ i < 4 := by
        intro hlt
        match i with
        | 0 => simp [bits4] at hi
        | 1 => simp [bits4] at hi
        | 2 => simp [bits4] at hi
        | 3 => simp [bits4] at hi
        | n + 4 => omega
      have hs := hπ i h4
      calc π i = π (π.symm i) := congrArg π hs.symm
        _ = i := π.apply_symm_apply i) =
    permGate π bits4 (fun i hi => by
      have h4 : ¬ i < 4 := by
        intro hlt
        match i with
        | 0 => simp [bits4] at hi
        | 1 => simp [bits4] at hi
        | 2 => simp [bits4] at hi
        | 3 => simp [bits4] at hi
        | n + 4 => omega
      have hs := hπ i h4
      calc π i = π (π.symm i) := congrArg π hs.symm
        _ = i := π.apply_symm_apply i) * shiftGate g := by
  apply Gate.ext; intro w; funext i
  change shiftFn g (fun j => w (π.symm j)) i = shiftFn g w (π.symm i)
  by_cases hi : i < 4
  · have hsi : π.symm i < 4 := by
      by_contra hge
      have hfix := hπ (π.symm i) hge
      have he : π.symm i = i := by
        calc π.symm i = π (π.symm (π.symm i)) := (π.apply_symm_apply _).symm
          _ = π (π.symm i) := congrArg π hfix
          _ = i := π.apply_symm_apply i
      omega
    simp [shiftFn, hi, hsi]
  · have hfix := hπ i hi
    simp only [shiftFn, hi, ite_false, hfix]
    have heq : (fun k => w (π.symm (k + 4))) = (fun k => w (k + 4)) := by
      funext k
      rw [hπ (k + 4) (by omega)]
    rw [heq]

private lemma shiftGate_comm_gR (g : Gate) : shiftGate g * gR = gR * shiftGate g :=
  shiftGate_comm_perm g rNatPerm (fun i hi => by match i with | 0 | 1 | 2 | 3 => omega | n + 4 => rfl)

private lemma shiftGate_comm_gS (g : Gate) : shiftGate g * gS = gS * shiftGate g :=
  shiftGate_comm_perm g sNatPerm (fun i hi => by match i with | 0 | 1 | 2 | 3 => omega | n + 4 => rfl)

/-! ## Section 2: Split unramified prime on `InvAux.DD.K = CyclotomicField 4 Q` -/

private lemma finrank_KQ : Module.finrank ℚ InvAux.KQ = 2 := by
  have h := IsCyclotomicExtension.finrank InvAux.KQ
    (Polynomial.cyclotomic.irreducible_rat (by norm_num : 0 < 4))
  rw [h]
  decide

private lemma card_br_KQ :
    @Fintype.card InvAux.DD.Br (Fintype.ofFinite _) = 2 := by
  let : Fintype InvAux.DD.Br := Fintype.ofFinite _
  letI : IsGalois ℚ InvAux.KQ := InvAux.DD.galois
  rw [Fintype.card_eq_nat_card]
  have h : Nat.card (InvAux.KQ ≃ₐ[ℚ] InvAux.KQ) = Module.finrank ℚ InvAux.KQ :=
    IsGalois.card_aut_eq_finrank ℚ InvAux.KQ
  exact h.trans finrank_KQ

private lemma exists_conj_KQ :
    ∃ σ : InvAux.DD.Br, σ ≠ 1 ∧ σ * σ = 1 ∧ (∀ τ : InvAux.DD.Br, τ = 1 ∨ τ = σ) ∧
      σ (IsCyclotomicExtension.zeta 4 ℚ InvAux.KQ) = -IsCyclotomicExtension.zeta 4 ℚ InvAux.KQ := by
  letI : Fintype InvAux.DD.Br := Fintype.ofFinite _
  have hcard : Fintype.card InvAux.DD.Br = 2 := card_br_KQ
  have hex : ∃ σ : InvAux.DD.Br, σ ≠ 1 := by
    by_contra h
    push Not at h
    have hsub : Subsingleton InvAux.DD.Br := ⟨fun a b => (h a).trans (h b).symm⟩
    have hle := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  obtain ⟨σ, hσne⟩ := hex
  have hall : ∀ τ : InvAux.DD.Br, τ = 1 ∨ τ = σ := by
    intro τ
    by_contra hnot
    push Not at hnot
    have hsub : ({1, σ, τ} : Finset InvAux.DD.Br).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hnot.2.symm]
      · simp [hσne.symm, hnot.1.symm]
    have hle : ({1, σ, τ} : Finset InvAux.DD.Br).card ≤ Fintype.card InvAux.DD.Br :=
      Finset.card_le_univ _
    omega
  have hσsq : σ * σ = 1 := by
    rcases hall (σ * σ) with h1 | h2
    · exact h1
    · exfalso
      exact hσne (mul_left_cancel (h2.trans (mul_one σ).symm))
  let σ' : InvAux.KQ ≃ₐ[ℚ] InvAux.KQ := σ
  set ζ : InvAux.KQ := IsCyclotomicExtension.zeta 4 ℚ InvAux.KQ
  have hζ_spec := IsCyclotomicExtension.zeta_spec 4 ℚ InvAux.KQ
  have hζ_sq : ζ ^ 2 = -1 := by
    have h4 : (ζ ^ 2) * (ζ ^ 2) = 1 := by rw [← pow_add]; exact hζ_spec.pow_eq_one
    have hne : ζ ^ 2 ≠ 1 := hζ_spec.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    exact (mul_self_eq_one_iff.mp h4).resolve_left hne
  have hσζ_ne : σ' ζ ≠ ζ := by
    intro heq
    apply hσne
    have htop := IsCyclotomicExtension.adjoin_primitive_root_eq_top (n := 4) (A := ℚ) (B := InvAux.KQ) hζ_spec
    have hfix : ∀ x ∈ Algebra.adjoin ℚ ({ζ} : Set InvAux.KQ), σ' x = x := by
      intro x hx
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
      · intro y hy; rw [Set.mem_singleton_iff.mp hy]; exact heq
      · intro r; exact σ'.commutes r
      · intro a b _ _ ha hb; rw [map_add, ha, hb]
      · intro a b _ _ ha hb; rw [map_mul, ha, hb]
    ext x
    exact hfix x (by rw [htop]; trivial)
  have hσζ_sq : (σ' ζ) ^ 2 = -1 := by rw [← map_pow, hζ_sq, map_neg, map_one]
  have hfac : (σ' ζ - ζ) * (σ' ζ + ζ) = 0 := by linear_combination hσζ_sq - hζ_sq
  have hσζ : σ' ζ = -ζ := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact (hσζ_ne (sub_eq_zero.mp h1)).elim
    · exact eq_neg_of_add_eq_zero_left h2
  exact ⟨σ, hσne, hσsq, hall, hσζ⟩

private lemma exists_split_prime_KQ :
    ∃ (q : Nat.Primes) (A : ℕ), 5 < q.val ∧ Unram InvAux.KQ q ∧ q.val ∣ A ^ 2 + 1 := by
  let N : ℕ := max 5 (NumberField.discr InvAux.KQ).natAbs
  let A : ℕ := 2 * Nat.factorial N
  let M : ℕ := A ^ 2 + 1
  have hM_gt : 1 < M := by
    have hpos : 0 < Nat.factorial N := Nat.factorial_pos N
    dsimp [M, A]; nlinarith
  let q0 : ℕ := Nat.minFac M
  have hq0_prime : Nat.Prime q0 := Nat.minFac_prime (by omega)
  have hq0_dvd : q0 ∣ M := Nat.minFac_dvd M
  have hq0_gt : N < q0 := by
    by_contra hle
    push Not at hle
    have hfac : q0 ∣ Nat.factorial N := Nat.dvd_factorial hq0_prime.pos hle
    have hA : q0 ∣ A := dvd_mul_of_dvd_right hfac 2
    have hA2 : q0 ∣ A ^ 2 := dvd_pow hA (by norm_num)
    have h1 : q0 ∣ 1 := (Nat.dvd_add_right hA2).mp hq0_dvd
    exact hq0_prime.not_dvd_one h1
  let q : Nat.Primes := ⟨q0, hq0_prime⟩
  have hq5 : 5 < q.val := lt_of_le_of_lt (le_max_left _ _) hq0_gt
  have hq_unram : Unram InvAux.KQ q := by
    intro hd
    have hnat : q0 ∣ (NumberField.discr InvAux.KQ).natAbs :=
      Int.natCast_dvd_natCast.mp (by simpa [Int.dvd_natAbs] using hd)
    have hne : (NumberField.discr InvAux.KQ).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero InvAux.KQ)
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hnat
    have hN : (NumberField.discr InvAux.KQ).natAbs ≤ N := le_max_right _ _
    omega
  exact ⟨q, A, hq5, hq_unram, hq0_dvd⟩

private lemma exists_split_unram_KQ (σ : InvAux.DD.Br) (hσne : σ ≠ 1) (hσsq : σ * σ = 1)
    (hall : ∀ τ : InvAux.DD.Br, τ = 1 ∨ τ = σ)
    (hσζ : σ (IsCyclotomicExtension.zeta 4 ℚ InvAux.KQ) = -IsCyclotomicExtension.zeta 4 ℚ InvAux.KQ) :
    ∃ (q : Nat.Primes) (u1 u2 : FinPlace InvAux.DD.K),
      5 < q.val ∧ Unram InvAux.DD.K q ∧ u1.1 = q ∧ u2.1 = q ∧ u1 ≠ u2 ∧
      VPlaceWeight u1.2 = 1 / 2 ∧ VPlaceWeight u2.2 = 1 / 2 ∧
      {br : InvAux.DD.Br | scriptHere InvAux.DD u2 br ≠ u1} = {1} := by
  obtain ⟨q, A, hq5, hq_unram, hq_dvd⟩ := exists_split_prime_KQ
  let σ' : InvAux.KQ ≃ₐ[ℚ] InvAux.KQ := σ
  have : Fact q.val.Prime := ⟨q.property⟩
  have hcard_emb : Fintype.card (FinEmb InvAux.KQ q) = 2 := by
    rw [Fintype.card_eq_nat_card]
    have h := NumberField.Embeddings.card InvAux.KQ (Conjectures.Bsd.SeedPlace.Cp q)
    rw [Fintype.card_eq_nat_card] at h
    exact h.trans finrank_KQ
  have hne_emb : Nonempty (FinEmb InvAux.KQ q) := Fintype.card_pos_iff.mp (by omega)
  let v1 : FinEmb InvAux.KQ q := Classical.arbitrary _
  let v2 : FinEmb InvAux.KQ q := v1.comp σ'.toRingHom
  set ζ : InvAux.KQ := IsCyclotomicExtension.zeta 4 ℚ InvAux.KQ
  have hσζ' : σ' ζ = -ζ := hσζ
  have hζ_spec := IsCyclotomicExtension.zeta_spec 4 ℚ InvAux.KQ
  have hζ_sq : ζ ^ 2 = -1 := by
    have h4 : (ζ ^ 2) * (ζ ^ 2) = 1 := by rw [← pow_add]; exact hζ_spec.pow_eq_one
    have hne : ζ ^ 2 ≠ 1 := hζ_spec.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    exact (mul_self_eq_one_iff.mp h4).resolve_left hne
  let αp : InvAux.KQ := (A : InvAux.KQ) + ζ
  let αm : InvAux.KQ := (A : InvAux.KQ) - ζ
  have hσαp : σ' αp = αm := by
    dsimp [αp, αm]
    rw [map_add, map_natCast, hσζ', sub_eq_add_neg]
  have hprod : αp * αm = ((A ^ 2 + 1 : ℕ) : InvAux.KQ) := by
    dsimp [αp, αm]
    push_cast
    linear_combination -hζ_sq
  have hnorm_p : ‖(q.val : Conjectures.Bsd.SeedPlace.Cp q)‖ < 1 := by
    rw [cp_norm_p]
    have hgt : (1 : ℝ) < q.val := by exact_mod_cast q.property.one_lt
    exact inv_lt_one_of_one_lt₀ hgt
  have hnorm_prod : ‖v1 αp‖ * ‖v1 αm‖ < 1 := by
    rw [← norm_mul, ← map_mul, hprod, map_natCast]
    obtain ⟨k, hk⟩ := hq_dvd
    rw [hk, Nat.cast_mul, norm_mul]
    have hk_le : ‖(k : Conjectures.Bsd.SeedPlace.Cp q)‖ ≤ 1 := by
      have h : ‖v1 (k : InvAux.KQ)‖ ≤ 1 :=
        finEmb_norm_le_one v1 ⟨(k : InvAux.KQ), isIntegral_natCast (R := ℤ) k⟩
      rwa [map_natCast] at h
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hk_le) hnorm_p
  have hnorm_αp_le : ‖v1 αp‖ ≤ 1 :=
    finEmb_norm_le_one v1 ⟨αp, (isIntegral_natCast (R := ℤ) A).add (hζ_spec.isIntegral (by norm_num))⟩
  have hnorm_αm_le : ‖v1 αm‖ ≤ 1 :=
    finEmb_norm_le_one v1 ⟨αm, (isIntegral_natCast (R := ℤ) A).sub (hζ_spec.isIntegral (by norm_num))⟩
  have hnorm_two : ‖v1 (2 : InvAux.KQ)‖ = 1 := by
    rw [show (2 : InvAux.KQ) = ((2 : ℕ) : InvAux.KQ) by norm_num, map_natCast]
    exact cp_norm_nat_unit.mpr (by intro hd; have := Nat.le_of_dvd (by norm_num) hd; omega)
  have hnorm_ζ : ‖v1 ζ‖ = 1 := by
    have h4 : ‖v1 ζ‖ ^ 4 = 1 := by
      rw [← norm_pow, ← map_pow, hζ_spec.pow_eq_one, map_one, norm_one]
    have hsq : ‖v1 ζ‖ ^ 2 = 1 := by
      have hfac : (‖v1 ζ‖ ^ 2 - 1) * (‖v1 ζ‖ ^ 2 + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · linarith
      · nlinarith [sq_nonneg ‖v1 ζ‖]
    have hfac2 : (‖v1 ζ‖ - 1) * (‖v1 ζ‖ + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac2 with h1 | h2
    · linarith
    · linarith [norm_nonneg (v1 ζ)]
  have hnorm_diff : ‖v1 αp - v1 αm‖ = 1 := by
    have hsub : αp - αm = 2 * ζ := by dsimp [αp, αm]; ring
    rw [← map_sub, hsub, map_mul, norm_mul, hnorm_two, hnorm_ζ, mul_one]
  have hne_norm : ‖v1 αp‖ ≠ ‖v2 αp‖ := by
    have hv2 : v2 αp = v1 αm := by change v1 (σ' αp) = v1 αm; rw [hσαp]
    rw [hv2]
    intro heq
    have hultra : ‖v1 αp - v1 αm‖ ≤ max ‖v1 αp‖ ‖v1 αm‖ := by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_eq (by rw [norm_neg])
    rw [hnorm_diff, heq, max_self] at hultra
    have h1 : ‖v1 αm‖ = 1 := le_antisymm hnorm_αm_le hultra
    rw [heq, h1, mul_one] at hnorm_prod
    exact lt_irrefl 1 hnorm_prod
  have hvp_ne : VPlace.mk v1 ≠ VPlace.mk v2 := by
    intro heq
    exact hne_norm (vplace_mk_eq_mk.mp heq αp)
  have hv12 : v1 ≠ v2 := fun e => hvp_ne (congrArg VPlace.mk e)
  have he_all : ∀ w : FinEmb InvAux.KQ q, w = v1 ∨ w = v2 := by
    intro w
    by_contra hnot
    push Not at hnot
    have h3 : ({v1, v2, w} : Finset (FinEmb InvAux.KQ q)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hnot.2.symm]
      · simp [hv12, hnot.1.symm]
    have hle : ({v1, v2, w} : Finset (FinEmb InvAux.KQ q)).card ≤ Fintype.card (FinEmb InvAux.KQ q) :=
      Finset.card_le_univ _
    omega
  have hv_all : ∀ w : FinEmb InvAux.KQ q, VPlace.mk w = VPlace.mk v1 ∨ VPlace.mk w = VPlace.mk v2 :=
    fun w => (he_all w).imp (congrArg VPlace.mk) (congrArg VPlace.mk)
  have hweight : ∀ v : VPlace InvAux.KQ q,
      (v = VPlace.mk v1 ∨ v = VPlace.mk v2) → VPlaceWeight v = 1 / 2 := by
    intro v hv
    have hwt_val : ∀ u : VPlace InvAux.KQ q, (u = VPlace.mk v1 ∨ u = VPlace.mk v2) →
        VPlaceWeight u = 1 / 2 := by
      intro u hu
      have hsum_u := vplace_sum_weight_mul (K := InvAux.KQ) (p := q)
        (fun x => if x = u then (1 : ℝ) else 0)
      have hl : ∑ x : VPlace InvAux.KQ q, VPlaceWeight x * (if x = u then 1 else 0) =
          VPlaceWeight u := by simp
      rw [hl] at hsum_u
      have hr : ∑ w : FinEmb InvAux.KQ q, (if VPlace.mk w = u then (1 : ℝ) else 0) = 1 := by
        rw [Fintype.sum_eq_add v1 v2 hv12]
        · rcases hu with rfl | rfl
          · simp [hvp_ne.symm]
          · simp [hvp_ne]
        · intro w hw
          exact absurd (he_all w) (by simp [hw.1, hw.2])
      rw [hr, hcard_emb] at hsum_u
      norm_num at hsum_u
      exact hsum_u
    exact hwt_val v hv
  let u1 : FinPlace InvAux.DD.K := ⟨q, VPlace.mk v1⟩
  let u2 : FinPlace InvAux.DD.K := ⟨q, VPlace.mk v2⟩
  have hu_ne : u1 ≠ u2 := by
    intro heq
    exact hvp_ne (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
  have hhere1 : scriptHere InvAux.DD u2 1 = u2 :=
    Sigma.ext rfl (heq_of_eq (congrArg VPlace.mk (by ext x; rfl)))
  have hhereσ : scriptHere InvAux.DD u2 σ = u1 := by
    refine Sigma.ext rfl (heq_of_eq (congrArg VPlace.mk ?_))
    ext x
    change v1 (σ (σ x)) = v1 x
    have hmul : σ (σ x) = (σ * σ) x := rfl
    rw [hmul, hσsq]
    rfl
  have hset : {br : InvAux.DD.Br | scriptHere InvAux.DD u2 br ≠ u1} = {1} := by
    ext br
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hne
      rcases hall br with rfl | rfl
      · rfl
      · exact (hne hhereσ).elim
    · rintro rfl
      rw [hhere1]
      exact hu_ne.symm
  exact ⟨q, u1, u2, hq5, hq_unram, rfl, rfl, hu_ne,
    hweight _ (Or.inl rfl), hweight _ (Or.inr rfl), hset⟩

/-! ## Section 3: Helper lemmas for `Op.Good`, `Op.cost`, `Op.IntegralAt`, and `BAction` -/

private lemma op_cost_zero_of_eq {S : Obj.{0}} {K G : Type} [Field K] [NumberField K]
    [Group G] [HIdx S] {n : Hy ℕ} [Fits S n] {A : Op S K G}
    (hA : A.Good n) (hc : Op.cost n A ≤ 0) : Op.cost n A = 0 :=
  hc.antisymm (op_cost_nonneg (Fits.large S (n := n)) hA)

private lemma op_good_gate_of_fits {D : Script} (g : Gate) :
    Op.Good D.n (Op.gate g : D.R) ∧ Op.cost D.n (Op.gate g : D.R) = 0 :=
  op_good_gate (S := D.S) (K := D.K) (n := D.n) (Fits.large D.S (n := D.n)) g

private lemma op_good_one_of_fits {D : Script} :
    Op.Good D.n (1 : D.R) ∧ Op.cost D.n (1 : D.R) = 0 :=
  op_good_one (S := D.S) (K := D.K) (G := Gate) (n := D.n) (Fits.large D.S (n := D.n))

private lemma op_good_int_mul_gate {D : Script} (m : ℤ) (g : Gate) :
    Op.Good D.n ((m : D.R) * Op.gate g) ∧ Op.cost D.n ((m : D.R) * Op.gate g) = 0 := by
  have hg := op_good_gate_of_fits (D := D) g
  have hnat : ∀ k : ℕ, Op.Good D.n ((k : D.R) * Op.gate g) ∧ Op.cost D.n ((k : D.R) * Op.gate g) = 0 := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      exact op_good_zero (Fits.large D.S (n := D.n))
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      have ha := op_good_add ih.1 hg.1
      refine ⟨ha.1, op_cost_zero_of_eq ha.1 ?_⟩
      exact ha.2.trans (by rw [ih.2, hg.2, max_self])
  cases m with
  | ofNat k => simpa using hnat k
  | negSucc k =>
    have hk := hnat (k + 1)
    rw [Int.cast_negSucc, neg_mul]
    have hn := op_good_neg hk.1
    exact ⟨hn.1, hn.2.trans hk.2⟩

private lemma op_good_add_zero {D : Script} {A B : D.R}
    (hA : Op.Good D.n A) (hcA : Op.cost D.n A = 0)
    (hB : Op.Good D.n B) (hcB : Op.cost D.n B = 0) :
    Op.Good D.n (A + B) ∧ Op.cost D.n (A + B) = 0 := by
  have h := op_good_add hA hB
  exact ⟨h.1, op_cost_zero_of_eq h.1 (h.2.trans (by rw [hcA, hcB, max_self]))⟩

private lemma op_good_sub_zero {D : Script} {A B : D.R}
    (hA : Op.Good D.n A) (hcA : Op.cost D.n A = 0)
    (hB : Op.Good D.n B) (hcB : Op.cost D.n B = 0) :
    Op.Good D.n (A - B) ∧ Op.cost D.n (A - B) = 0 := by
  have h := op_good_sub hA hB
  exact ⟨h.1, op_cost_zero_of_eq h.1 (h.2.trans (by rw [hcA, hcB, max_self]))⟩

private lemma op_good_mul_zero {D : Script} {A B : D.R}
    (hA : Op.Good D.n A) (hcA : Op.cost D.n A = 0)
    (hB : Op.Good D.n B) (hcB : Op.cost D.n B = 0) :
    Op.Good D.n (A * B) ∧ Op.cost D.n (A * B) = 0 := by
  have h := op_good_mul hA hB
  exact ⟨h.1, op_cost_zero_of_eq h.1 (h.2.trans (by rw [hcA, hcB, add_zero]))⟩

private lemma op_scalar_natCast_eq {D : Script} (k : ℕ) :
    (Op.scalar (S := D.S) (G := Gate) (std (k : D.K)) : D.R) = (k : D.R) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, Nat.cast_zero]
    exact op_scalar_zero
  | succ k ih =>
    have hadd : std (((k + 1 : ℕ) : D.K)) = std (k : D.K) + 1 := by
      rw [Nat.cast_succ]
      exact (hyMap₂_std (· + ·) (k : D.K) (1 : D.K)).symm
    rw [hadd, OpAlg.scalar_add, OpAlg.scalar_one, ih, Nat.cast_succ]

private lemma op_rat_inv_nat {D : Script} (k : ℕ) (hk : k ≠ 0) :
    Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) (std ((k : D.K)⁻¹)) : D.R) := by
  have hk_ne : (k : D.K) ≠ 0 := by exact_mod_cast hk
  have hstd_ne : std (k : D.K) ≠ 0 := by
    intro h
    have : (k : D.K) = 0 := by
      have heq := germ_eq.mp ((show germ ShelfModel.Stage.first (fun _ => (k : D.K)) =
        germ ShelfModel.Stage.first (fun _ => (0 : D.K)) from by
          rw [germ_const, germ_const]; exact h))
      obtain ⟨_, hi⟩ := heq.exists
      exact hi
    exact hk_ne this
  have hgk : Op.Good D.n (Op.scalar (S := D.S) (G := Gate) (std (k : D.K)) : D.R) := by
    rw [op_scalar_natCast_eq]
    simpa [op_gate_one] using (op_good_int_mul_gate (D := D) (k : ℤ) 1).1
  refine ⟨std (k : D.K), hstd_ne, hgk, ?_⟩
  have hmul : std (k : D.K) * std ((k : D.K)⁻¹) = std ((k : D.K) * (k : D.K)⁻¹) :=
    hyMap₂_std (· * ·) (k : D.K) ((k : D.K)⁻¹)
  rw [← op_scalar_mul, hmul, mul_inv_cancel₀ hk_ne]
  change Op.Good D.n (Op.scalar (S := D.S) (G := Gate) (1 : Hy D.K) : D.R)
  rw [op_scalar_one]
  exact op_good_one_of_fits.1

private lemma op_integralAt_inv_nat {D : Script} {q : Nat.Primes} (v : FinEmb D.K q)
    (k : ℕ) (hnd : ¬ q.val ∣ k) :
    Op.IntegralAt v (Op.scalar (S := D.S) (G := Gate) (std ((k : D.K)⁻¹)) : D.R) := by
  have : Fact q.val.Prime := ⟨q.property⟩
  refine op_integralAt_scalar v (j := ShelfModel.Stage.first) (xv := fun _ => (k : D.K)⁻¹)
    (germ_const _ _).symm (Eventually.of_forall fun _ => ?_)
  rw [map_inv₀, norm_inv, map_natCast, cp_norm_nat_unit.mpr hnd, inv_one]

private lemma op_rat_of_good {D : Script} {f : D.R} (hf : Op.Good D.n f) : Op.Rat D.n f :=
  op_good_rat hf

private lemma op_rat_add {D : Script} {f g : D.R} (hf : Op.Rat D.n f) (hg : Op.Rat D.n g) :
    Op.Rat D.n (f + g) := by
  obtain ⟨x, hx, hgx, hxf⟩ := hf
  obtain ⟨y, hy, hgy, hyg⟩ := hg
  refine ⟨x * y, mul_ne_zero hx hy, ?_, ?_⟩
  · rw [op_scalar_mul]; exact (op_good_mul hgx hgy).1
  · rw [op_scalar_mul, mul_add]
    have t1 : (Op.scalar (S := D.S) (G := Gate) x : D.R) * Op.scalar y * f =
        Op.scalar y * (Op.scalar x * f) := by
      rw [(op_scalar_commute x (Op.scalar (S := D.S) (G := Gate) y : D.R)).eq, mul_assoc]
    have t2 : (Op.scalar (S := D.S) (G := Gate) x : D.R) * Op.scalar y * g =
        Op.scalar x * (Op.scalar y * g) := by
      rw [mul_assoc]
    rw [t1, t2]
    exact (op_good_add (op_good_mul hgy hxf).1 (op_good_mul hgx hyg).1).1

private lemma op_rat_neg {D : Script} {f : D.R} (hf : Op.Rat D.n f) : Op.Rat D.n (-f) := by
  obtain ⟨x, hx, hgx, hxf⟩ := hf
  exact ⟨x, hx, hgx, by rw [mul_neg]; exact (op_good_neg hxf).1⟩

private lemma op_rat_sub {D : Script} {f g : D.R} (hf : Op.Rat D.n f) (hg : Op.Rat D.n g) :
    Op.Rat D.n (f - g) := by
  rw [sub_eq_add_neg]; exact op_rat_add hf (op_rat_neg hg)

private lemma op_rat_mul {D : Script} {f g : D.R} (hf : Op.Rat D.n f) (hg : Op.Rat D.n g) :
    Op.Rat D.n (f * g) := by
  obtain ⟨x, hx, hgx, hxf⟩ := hf
  obtain ⟨y, hy, hgy, hyg⟩ := hg
  refine ⟨x * y, mul_ne_zero hx hy, ?_, ?_⟩
  · rw [op_scalar_mul]; exact (op_good_mul hgx hgy).1
  · rw [op_scalar_mul]
    have he : Op.scalar x * Op.scalar y * (f * g) = (Op.scalar x * f) * (Op.scalar y * g) := by
      rw [mul_assoc (Op.scalar x), mul_assoc (Op.scalar x), ← mul_assoc (Op.scalar y) f g,
        (op_scalar_commute y f).eq, mul_assoc f, ← mul_assoc (Op.scalar x)]
    rw [he]
    exact (op_good_mul hxf hyg).1

private lemma baction_act_zero {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V) :
    P.act 0 = 0 := by
  have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_of_good (op_good_zero (Fits.large D.S (n := D.n))).1
  have h := P.act_add h0 h0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private lemma baction_act_neg {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)
    {T : D.Bop} (hT : scriptBopRat D T) : P.act (-T) = -P.act T := by
  have hn : scriptBopRat D (-T) := fun br => op_rat_neg (hT br)
  have h := P.act_add hT hn
  rw [add_neg_cancel, baction_act_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma baction_act_sub {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)
    {T U : D.Bop} (hT : scriptBopRat D T) (hU : scriptBopRat D U) :
    P.act (T - U) = P.act T - P.act U := by
  have hn : scriptBopRat D (-U) := fun br => op_rat_neg (hU br)
  rw [sub_eq_add_neg, P.act_add hT hn, baction_act_neg P hU, sub_eq_add_neg]

private lemma hot_add {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
    (P : Board D W s) (u : FinPlace D.K) {T U : D.Bop}
    (hT : scriptBopRat D T) (hU : scriptBopRat D U) :
    P.hot u (T + U) = P.hot u T + P.hot u U := by
  have h1 := P.sync hT 0 0 u
  have h2 := P.sync hU 0 0 u
  have h3 := P.sync (fun br => op_rat_add (hT br) (hU br)) 0 0 u
  have h4 := WC.Sound.addSync h1 h2
  exact h3.unique (P.act_add hT hU ▸ h4)

private lemma hot_neg {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
    (P : Board D W s) (u : FinPlace D.K) {T : D.Bop} (hT : scriptBopRat D T) :
    P.hot u (-T) = -P.hot u T := by
  have h1 := P.sync hT 0 0 u
  have h2 := P.sync (fun br => op_rat_neg (hT br)) 0 0 u
  have h3 := WC.Sound.negSync h1
  exact h2.unique (baction_act_neg P.toBAction hT ▸ h3)

private lemma hot_sub {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
    (P : Board D W s) (u : FinPlace D.K) {T U : D.Bop}
    (hT : scriptBopRat D T) (hU : scriptBopRat D U) :
    P.hot u (T - U) = P.hot u T - P.hot u U := by
  have hn : scriptBopRat D (-U) := fun br => op_rat_neg (hU br)
  rw [sub_eq_add_neg, hot_add P u hT hn, hot_neg P u hU, sub_eq_add_neg]

private lemma hot_mul {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
    (P : Board D W s) (u : FinPlace D.K) {T U : D.Bop}
    (hT : scriptBopRat D T) (hU : scriptBopRat D U) :
    P.hot u (T * U) = (P.hot u T).comp (P.hot u U) := by
  have h1 := P.sync hT 0 0 u
  have h2 := P.sync hU 0 0 u
  have h3 := P.sync (fun br => op_rat_mul (hT br) (hU br)) 0 0 u
  have h4 := WC.Sound.compSync h1 h2
  exact h3.unique (P.act_mul hT hU ▸ h4)

private lemma hot_one {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
    (P : Board D W s) (u : FinPlace D.K) :
    P.hot u 1 = (P.loc u).id := by
  have h1 := P.sync (fun _ => op_rat_of_good op_good_one_of_fits.1) 0 0 u
  have h2 := (WC.Sound.spec_id (P.can 0) u).sync
  exact h1.unique (P.act_one.symm ▸ h2)

private lemma hot_zero {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
    (P : Board D W s) (u : FinPlace D.K) :
    P.hot u 0 = 0 := by
  have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_of_good (op_good_zero (Fits.large D.S (n := D.n))).1
  have h := hot_add P u h0 h0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private lemma hot_eq_zero_of_map_bot {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
    (P : Board D W s) (u : FinPlace D.K) {T : D.Bop} (hT : scriptBopRat D T)
    {U : P.obj.Cut} (hmap : (P.act T).map U ≤ ⊥) {x : P.loc u}
    (hx : x ∈ (P.can 0).red u U) : P.hot u T x = 0 := by
  have hc := WC.Sound.carries (P.sync hT 0 0 u) hmap
  have hm := hc hx
  have hrb : (P.coat 0).bundle.red u ⊥ = ⊥ := WC.Sound.red_bot (P.can 0) u
  exact Tower.Sub.mem_bot.mp (hrb ▸ hm)

private lemma commute_pure_of_gate {D : Script} {f : D.R} (hf : Op.Pure f) (g : Gate) :
    Commute f (Op.gate g) :=
  OpAlg.pure_commute_gate hf g

private lemma tape_stable_of_commute {D : Script} {S : Square D} [TapeTheory]
    {T f : D.R} (hT : Op.Rat D.n T) (hf : Op.Rat D.n f) (hc : Commute f T) :
    S.tape.Stable f (S.tape.act T).range := by
  change (S.tape.act f).map ((S.tape.act T).map ⊤) ≤ (S.tape.act T).map ⊤
  rw [← Stage.Obj.Hom.comp_map,
    show (S.tape.act f).comp (S.tape.act T) = S.tape.act (f * T) from (S.tape_valid.act_mul hf hT).symm,
    hc.eq,
    show S.tape.act (T * f) = (S.tape.act T).comp (S.tape.act f) from S.tape_valid.act_mul hT hf,
    Stage.Obj.Hom.comp_map]
  exact (S.tape.act T).map_mono le_top

private lemma tape_sp_of_commute_pure {D : Script} {S : Square D} [TapeTheory]
    {T : D.R} (hT : Op.Rat D.n T) (hc : ∀ f : D.R, Op.Pure f → Commute f T) :
    S.tape.Sp (S.tape.act T).range :=
  fun _ hf hp => tape_stable_of_commute hT (op_rat_of_good hf) (hc _ hp)

private lemma tape_digAct_laws {D : Script} {S : Square D} [TapeTheory]
    (q : Nat.Primes) (d : ℝ) :
    (S.tape.digAct q d 1 = Stage.Obj.id (S.V d).obj) ∧
    (∀ f g : D.R, Op.Good D.n f → Op.Good D.n g →
      S.tape.digAct q d (f + g) = S.tape.digAct q d f + S.tape.digAct q d g) ∧
    (∀ f g : D.R, Op.Good D.n f → Op.Good D.n g →
      S.tape.digAct q d (f * g) = (S.tape.digAct q d f).comp (S.tape.digAct q d g)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := S.tape_valid.digit_act q d op_good_one_of_fits.1 (w := d) (w' := d)
      (by rw [op_good_one_of_fits.2, add_zero])
    rw [S.tape_valid.digit_self q d, cab_send_one_self S.toCabinet d] at h1
    exact h1.symm
  · intro f g hf hg
    let w' := d + max (Op.cost D.n f) (Op.cost D.n g)
    have hcf : d + Op.cost D.n f ≤ w' := by linarith [le_max_left (Op.cost D.n f) (Op.cost D.n g)]
    have hcg : d + Op.cost D.n g ≤ w' := by linarith [le_max_right (Op.cost D.n f) (Op.cost D.n g)]
    have hsum := S.tape_valid.digit_act q d (op_good_add hf hg).1 (script_wc_add hf hg hcf hcg)
    rw [S.tape_valid.digit_self q d, cab_send_add S.toCabinet hf hg hcf hcg] at hsum
    have hcomp_add : ∀ x, S.tape.digAct q d (f + g) x =
        S.tape.digit q d w' (S.send f d w' x) + S.tape.digit q d w' (S.send g d w' x) := by
      intro x
      have hx := DFunLike.congr_fun hsum.symm x
      change S.tape.digAct q d (f + g) x = S.tape.digit q d w' (S.send f d w' x + S.send g d w' x) at hx
      rw [hx, map_add]
    apply Stage.Obj.Hom.ext; intro x
    rw [hcomp_add x, Stage.Obj.Hom.add_apply]
    have hf1 := DFunLike.congr_fun (S.tape_valid.digit_act q d hf hcf) x
    have hg1 := DFunLike.congr_fun (S.tape_valid.digit_act q d hg hcg) x
    rw [S.tape_valid.digit_self q d] at hf1 hg1
    exact congrArg₂ (· + ·) hf1 hg1
  · intro f g hf hg
    let v := d + Op.cost D.n g
    let w' := v + Op.cost D.n f
    have hmul := S.tape_valid.digit_act q d (op_good_mul hf hg).1 (w := d) (w' := w')
      (script_wc_mul hf hg (u := d) (v := v) (w := w') le_rfl le_rfl)
    rw [S.tape_valid.digit_self q d, cab_send_mul S.toCabinet hf hg (u := d) (v := v) (w := w') le_rfl le_rfl] at hmul
    apply Stage.Obj.Hom.ext; intro x
    have hx := DFunLike.congr_fun hmul.symm x
    change S.tape.digAct q d (f * g) x = S.tape.digit q d w' (S.send f v w' (S.send g d v x)) at hx
    rw [hx]
    have hf1 := DFunLike.congr_fun (S.tape_valid.digit_act q d hf (w := v) (w' := w') le_rfl) (S.send g d v x)
    have hg1 := DFunLike.congr_fun (S.tape_valid.digit_act q d hg (w := d) (w' := v) le_rfl) x
    rw [S.tape_valid.digit_self q d] at hg1
    change S.tape.digit q d w' (S.send f v w' (S.send g d v x)) =
      S.tape.digAct q d f (S.tape.digit q d v (S.send g d v x)) at hf1
    change S.tape.digit q d v (S.send g d v x) = S.tape.digAct q d g x at hg1
    rw [hf1, hg1]
    rfl

private lemma view_bot_eq {D : Script} [TapeTheory] (S : FoldedSqFixed D) (s : S.menu) :
    S.view s ⊥ = ⊥ := by
  letI : Fintype D.Br := Fintype.ofFinite _
  have h0 : Op.Rat D.n (0 : D.R) := op_rat_of_good (op_good_zero (Fits.large D.S (n := D.n))).1
  have h1 : Op.Rat D.n (1 : D.R) := op_rat_of_good op_good_one_of_fits.1
  have rat (A : Set D.Br) : scriptBopRat D (scriptProj D A) := by
    intro b; unfold scriptProj; split <;> assumption
  have hcov : ∀ t : Finset D.Br, ∀ X : (S.slot s).obj.Cut,
      len (((S.slot s).pr (t : Set D.Br)).map X) ≤ ∑ b ∈ t, len ((S.slot s).branch b X) := by
    intro t X
    induction t using Finset.induction_on with
    | empty =>
      have he : scriptProj D ∅ = 0 := by funext b; simp [scriptProj]
      rw [BAction.pr, Finset.coe_empty, he, baction_act_zero, Stage.Obj.Hom.zero_map,
        Stage.Obj.Cut.len_bot, Finset.sum_empty]
    | @insert b t hbt ih =>
      have he : scriptProj D (↑(insert b t : Finset D.Br)) =
          scriptProj D {b} + scriptProj D (↑t) := by
        funext i
        by_cases hi : i = b
        · subst hi; simp [scriptProj, hbt]
        · simp [scriptProj, hi]
      have ha : (S.slot s).pr (↑(insert b t : Finset D.Br)) =
          (S.slot s).pr {b} + (S.slot s).pr (↑t) := by
        unfold BAction.pr
        rw [he, (S.slot s).act_add (rat _) (rat _)]
      have hs : ((S.slot s).pr (↑(insert b t : Finset D.Br))).map X ≤
          (S.slot s).branch b X ⊔ ((S.slot s).pr (↑t)).map X := by
        rw [ha]
        apply Stage.Obj.Hom.map_le.mpr
        intro x hx
        exact Stage.Obj.Cut.mem_sup.mpr
          ⟨_, ((S.slot s).pr {b}).map_mem hx, _, ((S.slot s).pr (↑t)).map_mem hx, rfl⟩
      rw [Finset.sum_insert hbt]
      refine (len_mono hs).trans (le_trans ?_ (add_le_add le_rfl ih))
      rw [← len_val]
      exact le_add_of_nonneg_left (Stage.Obj.Cut.len_nonneg _)
  have hu : (S.slot s).pr (↑(Finset.univ : Finset D.Br)) = (S.slot s).obj.id := by
    have he : scriptProj D (↑(Finset.univ : Finset D.Br)) = 1 := by funext b; simp [scriptProj]
    rw [BAction.pr, he, (S.slot s).act_one]
  have hb := hcov Finset.univ (S.view s ⊥)
  rw [hu, Stage.Obj.Hom.id_map] at hb
  have hzero : ∀ b : D.Br, len ((S.slot s).branch b (S.view s ⊥)) = 0 := by
    intro b
    rw [S.tie.len_branch s b S.tie.bot, Stage.Obj.Cut.len_bot, mul_zero]
  simp only [hzero, Finset.sum_const_zero] at hb
  exact (eq_of_len_eq (bot_le : (⊥ : (S.slot s).obj.Cut) ≤ S.view s ⊥)
    (le_antisymm (len_mono (bot_le : (⊥ : (S.slot s).obj.Cut) ≤ S.view s ⊥))
      (hb.trans_eq Stage.Obj.Cut.len_bot.symm))).symm

private lemma view_top_eq {D : Script} [TapeTheory] (S : FoldedSqFixed D) (s : S.menu) :
    S.view s ⊤ = ⊤ := by
  obtain ⟨w, hw⟩ := S.surj s
  have ha : History.Active ([] : S.tape.Hist) := by simp [History.Active, History.At]
  have hb : History.On S.Good ([] : S.tape.Hist) := by simp [History.On]
  have hv := S.tie.ev_le ha hb s (max w 0)
  have hsol : S.tape.sol [] (max w 0) = ⊤ := by rw [S.tape_valid.sol_nil]; rfl
  have hhn : S.tape.hn [] (max w 0) = ⊤ :=
    let : Fact S.tape.Valid := ⟨S.tape_valid⟩
    S.tape.hn_top (B := []) (by simp)
  rw [hsol, hhn, Stage.Obj.Hom.map_top] at hv
  have hsurj : Function.Surjective (S.ev s (max w 0)) := by
    by_cases hw0 : 0 ≤ w
    · rw [max_eq_left hw0]; exact hw
    · have hsub := cab_subsingleton_V S.toCabinet (le_of_not_ge hw0)
      have hsub_s : Subsingleton (S.slot s).obj :=
        ⟨fun x y => by
          obtain ⟨a, rfl⟩ := hw x
          obtain ⟨b, rfl⟩ := hw y
          exact congrArg (S.ev s w) (Subsingleton.elim a b)⟩
      exact fun x => ⟨0, Subsingleton.elim _ _⟩
  rw [Stage.Obj.Hom.range_eq_top.mpr hsurj] at hv
  exact top_unique hv

private lemma view_act_range {D : Script} [TapeTheory] (S : FoldedSqFixed D)
    (s : S.menu) {T : D.R} (hT : Op.Good D.n T) :
    S.view s (S.tape.act T).range = ((S.slot s).vert T).range := by
  have h := (S.tie.show_grade s S.tie.top S.tie.bot hT).2
  rw [sup_bot_eq, view_top_eq, view_bot_eq, sup_bot_eq] at h
  exact h

private lemma good_act_range {D : Script} [TapeTheory] (S : FoldedSqFixed D)
    {T : D.R} (hT : Op.Good D.n T) :
    S.Good (S.tape.act T).range := by
  have h := (S.tie.grade S.tie.top S.tie.bot hT).2
  rwa [sup_bot_eq] at h

private lemma fine_act_range {D : Script} [TapeTheory] (S : FoldedSqFixed D)
    {T : D.R} (hT : Op.Good D.n T) :
    S.Fine (S.tape.act T).range := by
  letI : Fact S.tape.Valid := ⟨S.tape_valid⟩
  exact ⟨good_act_range S hT, S.tape_valid.small_map hT S.tape.small_top⟩

private lemma slot_good_view_range {D : Script} [TapeTheory] (S : FoldedSqFixed D)
    (s : S.menu) {T : D.R} (hT : Op.Good D.n T) (hcT : Op.cost D.n T = 0) :
    ((S.slot s).can s.val.width).Good (S.view s (S.tape.act T).range) := by
  let A : S.W.Bundle := (S.slot s).can s.val.width
  have hfee : A.Fee A ((S.slot s).vert T) 0 :=
    (S.full s).integral hT s.val.width s.val.width (by rw [hcT, add_zero])
  have hreb := WC.Sound.rebate hfee ⊤ ⊥ ∅ (fun _ => 0) (by simp)
  simp only [Finset.sum_empty, WithBot.coe_zero, add_zero, WC.Sound.deg_bot, sup_bot_eq] at hreb
  have hrange : ((S.slot s).vert T).map ⊤ = S.view s (S.tape.act T).range :=
    (view_act_range S s hT).symm
  intro hbot
  have hdeg_bot : A.deg (((S.slot s).vert T).map ⊤) = ⊥ := hrange.symm ▸ hbot
  have hle_bot : A.deg ⊤ ≤ ⊥ :=
    hreb.trans_eq ((congrArg (fun z : WithBot ℝ =>
      A.deg (⊤ ⊓ ((S.slot s).vert T).comap ⊥) + z) hdeg_bot).trans (WithBot.add_bot _))
  exact WC.Sound.good_top A (le_bot_iff.mp hle_bot)

private lemma sol_mono_of_lat_le {D : Script} {S : Square D} [TapeTheory]
    {A B : S.tape.Hist} (h : ∀ v, S.tape.lat A v ≤ S.tape.lat B v) (w : ℝ) :
    S.tape.sol A w ≤ S.tape.sol B w := by
  unfold Tape.sol
  refine sSup_le_sSup ?_
  intro Y hY x hx v
  exact h v (hY x hx v)

/-! ## Section 4: Main Reduction Theorem (`T -> not BlockInitialTheoryFixed`) -/

set_option maxHeartbeats 800000 in
theorem blockRebuildTheoryFixed_imp_not_blockInitialTheoryFixed :
    Conjectures.Bsd.ShaOpsSweetspotV2.BlockRebuildTheoryFixed →
    ¬ Conjectures.Bsd.ShaInitialV2.Fixed.BlockInitialTheoryFixed := by
  intro hReb hInit
  let : TapeTheory := Conjectures.Bsd.ShaAvImpossibleV1TapeTheory
  let : FlagTheory.{1} := Conjectures.Bsd.ShaAvImpossibleV1FlagTheory
  have : RebuildTheoryFixed := hReb
  have : InitialTheoryFixed := hInit
  let D : Script := InvAux.DD
  obtain ⟨_, _, hstart⟩ := InitialTheoryFixed.start
  obtain ⟨M0, hM0_menu, _⟩ := hstart D InvAux.invDD InvAux.roomDD
  let S : FoldedSqFixed D := M0.toFoldedSqFixed
  have hS_menu : S.menu = ⊤ := hM0_menu
  letI : Fact S.tape.Valid := ⟨S.tape_valid⟩
  obtain ⟨σ, hσne, hσsq, hbr_all, hσζ⟩ := exists_conj_KQ
  obtain ⟨q, u1, u2, hq5, hq_unram, hu1_fst, hu2_fst, hu_ne, hw1, hw2, hhere_set⟩ :=
    exists_split_unram_KQ σ hσne hσsq hbr_all hσζ
  have hfinrank2 : scriptGFixed D = 2 := by
    change (Module.finrank ℚ InvAux.KQ : ℝ) = 2
    rw [finrank_KQ]; norm_num
  have hram_zero : ∀ s : Stamp, s.ram D q = 0 := by
    intro s
    haveI : Fact q.val.Prime := ⟨q.property⟩
    unfold Stamp.ram diffLog
    have hnorm1 : ‖(NumberField.discr D.K : Conjectures.Bsd.SeedPlace.Cp q)‖ = 1 :=
      cp_norm_int_unit.mpr hq_unram
    rw [hnorm1, Real.log_one]
    ring
  let zOp : D.R := 1 - Op.gate (gR * gR)
  let aOp : D.R := zOp * Op.gate gS
  let bOp : D.R := zOp * Op.gate (gR * gS)
  let E11 : D.R := (zOp + zOp) + (aOp + aOp)
  let E22 : D.R := (zOp + zOp) - (aOp + aOp)
  let E21 : D.R := bOp * E11
  let Zp : D.R := (1 + Op.gate (gR * gR)) + (1 + Op.gate (gR * gR)) +
    ((1 + Op.gate (gR * gR)) + (1 + Op.gate (gR * gR)))
  have hmul_g : ∀ g h : Gate, (Op.gate g : D.R) * Op.gate h = Op.gate (g * h) :=
    fun g h => (op_gate_mul (S := D.S) (K := D.K) g h).symm
  have hone_g : (Op.gate 1 : D.R) = 1 := op_gate_one
  have hz_sq : zOp * zOp = zOp + zOp := by
    dsimp [zOp]
    simp only [sub_mul, mul_sub, one_mul, mul_one, hmul_g, gR2_sq, hone_g]
    abel
  have hzg2 : zOp * Op.gate (gR * gR) = -zOp := by
    dsimp [zOp]
    rw [sub_mul, one_mul, hmul_g, gR2_sq, hone_g]
    abel
  have hz_comm_gS : zOp * Op.gate gS = Op.gate gS * zOp := by
    dsimp [zOp]
    rw [sub_mul, mul_sub, one_mul, mul_one, hmul_g, hmul_g, gR2_comm_gS]
  have hz_comm_gR : zOp * Op.gate gR = Op.gate gR * zOp := by
    dsimp [zOp]
    rw [sub_mul, mul_sub, one_mul, mul_one, hmul_g, hmul_g, gR2_comm_gR]
  have hz_comm_gRS : zOp * Op.gate (gR * gS) = Op.gate (gR * gS) * zOp := by
    rw [← hmul_g, ← mul_assoc, hz_comm_gR, mul_assoc, hz_comm_gS, ← mul_assoc]
  have ha_sq : aOp * aOp = zOp + zOp := by
    dsimp [aOp]
    rw [mul_assoc, ← mul_assoc (Op.gate gS) zOp, ← hz_comm_gS, mul_assoc zOp, hmul_g, gS_sq,
      hone_g, mul_one, hz_sq]
  have hb_sq : bOp * bOp = zOp + zOp := by
    have hgs : (gR * gS) * (gR * gS) = 1 := by
      apply Gate.ext; intro w; funext i
      change w (sNatPerm.symm (rNatPerm.symm (sNatPerm.symm (rNatPerm.symm i)))) = w i
      congr 1
      match i with | 0 | 1 | 2 | 3 | n + 4 => rfl
    dsimp [bOp]
    rw [mul_assoc, ← mul_assoc (Op.gate (gR * gS)) zOp, ← hz_comm_gRS, mul_assoc zOp,
      hmul_g, hgs, hone_g, mul_one, hz_sq]
  have hab_add_ba : aOp * bOp + bOp * aOp = 0 := by
    have h1 : aOp * bOp = -(zOp + zOp) * Op.gate gR := by
      dsimp [aOp, bOp]
      rw [mul_assoc zOp (Op.gate gS), ← mul_assoc (Op.gate gS) zOp, ← hz_comm_gS,
        mul_assoc zOp, ← mul_assoc zOp zOp, hz_sq,
        hmul_g, show gS * (gR * gS) = (gR * gR) * gR by rw [← mul_assoc, gS_gR_gS],
        ← hmul_g, ← mul_assoc, show (zOp + zOp) * Op.gate (gR * gR) = -(zOp + zOp) from by
          rw [add_mul, hzg2]; abel]
    have h2 : bOp * aOp = (zOp + zOp) * Op.gate gR := by
      dsimp [aOp, bOp]
      rw [mul_assoc zOp (Op.gate (gR * gS)), ← mul_assoc (Op.gate (gR * gS)) zOp, ← hz_comm_gRS,
        mul_assoc zOp, ← mul_assoc zOp zOp, hz_sq,
        hmul_g, show (gR * gS) * gS = gR by rw [mul_assoc, gS_sq, mul_one]]
    rw [h1, h2, neg_mul, neg_add_cancel]
  have hza : zOp * aOp = aOp + aOp := by
    dsimp [aOp]; rw [← mul_assoc, hz_sq, add_mul]
  have haz : aOp * zOp = aOp + aOp := by
    dsimp [aOp]; rw [mul_assoc, ← hz_comm_gS, ← mul_assoc, hz_sq, add_mul]
  have hzb : zOp * bOp = bOp + bOp := by
    dsimp [bOp]; rw [← mul_assoc, hz_sq, add_mul]
  have hbz : bOp * zOp = bOp + bOp := by
    dsimp [bOp]; rw [mul_assoc, ← hz_comm_gRS, ← mul_assoc, hz_sq, add_mul]
  have hE11_sq : E11 * E11 = (8 : D.R) * E11 := by
    dsimp [E11]
    have h1 : (zOp + zOp + (aOp + aOp)) * (zOp + zOp + (aOp + aOp)) =
        (4 : D.R) * (zOp * zOp + zOp * aOp + aOp * zOp + aOp * aOp) := by noncomm_ring
    rw [h1, hz_sq, hza, haz, ha_sq]
    noncomm_ring
  have hE22_sq : E22 * E22 = (8 : D.R) * E22 := by
    dsimp [E22]
    have h1 : (zOp + zOp - (aOp + aOp)) * (zOp + zOp - (aOp + aOp)) =
        (4 : D.R) * (zOp * zOp - zOp * aOp - aOp * zOp + aOp * aOp) := by noncomm_ring
    rw [h1, hz_sq, hza, haz, ha_sq]
    noncomm_ring
  have hE11_E22 : E11 * E22 = 0 := by
    dsimp [E11, E22]
    have h1 : (zOp + zOp + (aOp + aOp)) * (zOp + zOp - (aOp + aOp)) =
        (4 : D.R) * (zOp * zOp - zOp * aOp + aOp * zOp - aOp * aOp) := by noncomm_ring
    rw [h1, hz_sq, hza, haz, ha_sq]
    noncomm_ring
  have hE22_E11 : E22 * E11 = 0 := by
    dsimp [E11, E22]
    have h1 : (zOp + zOp - (aOp + aOp)) * (zOp + zOp + (aOp + aOp)) =
        (4 : D.R) * (zOp * zOp + zOp * aOp - aOp * zOp - aOp * aOp) := by noncomm_ring
    rw [h1, hz_sq, hza, haz, ha_sq]
    noncomm_ring
  have hb_E11 : bOp * E11 = E22 * bOp := by
    dsimp [E11, E22]
    have hba : bOp * aOp = -(aOp * bOp) := eq_neg_of_add_eq_zero_right hab_add_ba
    have h1 : bOp * (zOp + zOp + (aOp + aOp)) = (2 : D.R) * (bOp * zOp + bOp * aOp) := by noncomm_ring
    have h2 : (zOp + zOp - (aOp + aOp)) * bOp = (2 : D.R) * (zOp * bOp - aOp * bOp) := by noncomm_ring
    rw [h1, h2, hbz, hzb, hba, sub_eq_add_neg]
  have hE11_E21 : E11 * E21 = 0 := by
    dsimp [E21]; rw [hb_E11, ← mul_assoc, hE11_E22, zero_mul]
  have hE11_b_E11 : E11 * bOp * E11 = 0 := by
    rw [mul_assoc, hE11_E21]
  have hb_E21 : bOp * E21 = (4 : D.R) * E11 := by
    dsimp [E21]
    rw [← mul_assoc, hb_sq]
    dsimp [E11]
    have h1 : (zOp + zOp) * (zOp + zOp + (aOp + aOp)) =
        (2 : D.R) * (zOp * zOp + zOp * zOp + zOp * aOp + zOp * aOp) := by noncomm_ring
    rw [h1, hz_sq, hza]
    noncomm_ring
  have hE11b_E21 : (E11 * bOp) * E21 = (32 : D.R) * E11 := by
    rw [mul_assoc, hb_E21,
      show E11 * ((4 : D.R) * E11) = (4 : D.R) * (E11 * E11) by noncomm_ring,
      hE11_sq]
    noncomm_ring
  have hE11_add_E22 : E11 + E22 = (4 : D.R) * zOp := by
    dsimp [E11, E22]; noncomm_ring
  have hZp_mul_z : Zp * zOp = 0 := by
    have h1 : Zp = (4 : D.R) * (1 + Op.gate (gR * gR)) := by dsimp [Zp]; noncomm_ring
    have h2 : (1 + Op.gate (gR * gR) : D.R) * (1 - Op.gate (gR * gR)) = 0 := by
      simp only [add_mul, mul_sub, one_mul, mul_one, hmul_g, gR2_sq, hone_g]
      abel
    rw [h1, mul_assoc]
    change (4 : D.R) * ((1 + Op.gate (gR * gR)) * (1 - Op.gate (gR * gR))) = 0
    rw [h2, mul_zero]
  have hZp_add_4z : Zp + (4 : D.R) * zOp = (8 : D.R) := by
    dsimp [Zp, zOp]; noncomm_ring; simp
  have hE11_z : E11 * zOp = (2 : D.R) * E11 := by
    dsimp [E11]
    have h1 : (zOp + zOp + (aOp + aOp)) * zOp = (2 : D.R) * (zOp * zOp + aOp * zOp) := by noncomm_ring
    rw [h1, hz_sq, haz]
  have hE22_z : E22 * zOp = (2 : D.R) * E22 := by
    dsimp [E22]
    have h1 : (zOp + zOp - (aOp + aOp)) * zOp = (2 : D.R) * (zOp * zOp - aOp * zOp) := by noncomm_ring
    rw [h1, hz_sq, haz]
  have hz_good : Op.Good D.n zOp ∧ Op.cost D.n zOp = 0 :=
    op_good_sub_zero op_good_one_of_fits.1 op_good_one_of_fits.2
      (op_good_gate_of_fits (D := D) (gR * gR)).1 (op_good_gate_of_fits (D := D) (gR * gR)).2
  have ha_good : Op.Good D.n aOp ∧ Op.cost D.n aOp = 0 :=
    op_good_mul_zero hz_good.1 hz_good.2
      (op_good_gate_of_fits (D := D) gS).1 (op_good_gate_of_fits (D := D) gS).2
  have hb_good : Op.Good D.n bOp ∧ Op.cost D.n bOp = 0 :=
    op_good_mul_zero hz_good.1 hz_good.2
      (op_good_gate_of_fits (D := D) (gR * gS)).1 (op_good_gate_of_fits (D := D) (gR * gS)).2
  have h2z_good := op_good_add_zero hz_good.1 hz_good.2 hz_good.1 hz_good.2
  have h2a_good := op_good_add_zero ha_good.1 ha_good.2 ha_good.1 ha_good.2
  have hE11_good : Op.Good D.n E11 ∧ Op.cost D.n E11 = 0 :=
    op_good_add_zero h2z_good.1 h2z_good.2 h2a_good.1 h2a_good.2
  have hE22_good : Op.Good D.n E22 ∧ Op.cost D.n E22 = 0 :=
    op_good_sub_zero h2z_good.1 h2z_good.2 h2a_good.1 h2a_good.2
  have hE21_good : Op.Good D.n E21 ∧ Op.cost D.n E21 = 0 :=
    op_good_mul_zero hb_good.1 hb_good.2 hE11_good.1 hE11_good.2
  have h1p_good := op_good_add_zero op_good_one_of_fits.1 op_good_one_of_fits.2
    (op_good_gate_of_fits (D := D) (gR * gR)).1 (op_good_gate_of_fits (D := D) (gR * gR)).2
  have h2p_good := op_good_add_zero h1p_good.1 h1p_good.2 h1p_good.1 h1p_good.2
  have hZp_good : Op.Good D.n Zp ∧ Op.cost D.n Zp = 0 :=
    op_good_add_zero h2p_good.1 h2p_good.2 h2p_good.1 h2p_good.2
  let X1 : S.tape.Cut := (S.tape.act E11).range
  let X2 : S.tape.Cut := (S.tape.act E22).range
  let Xz : S.tape.Cut := (S.tape.act zOp).range
  let Xp : S.tape.Cut := (S.tape.act Zp).range
  have hFine_X1 : S.Fine X1 := fine_act_range S hE11_good.1
  have hSmall_Xz : S.tape.Small Xz := S.tape_valid.small_map hz_good.1 S.tape.small_top
  have hSmall_Xp : S.tape.Small Xp := S.tape_valid.small_map hZp_good.1 S.tape.small_top
  have hSmall_X2 : S.tape.Small X2 := S.tape_valid.small_map hE22_good.1 S.tape.small_top
  have hrat_inv : ∀ k : ℕ, k ≠ 0 → Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) (std ((k : D.K)⁻¹)) : D.R) :=
    op_rat_inv_nat
  have hinv_nat_mul : ∀ k : ℕ, k ≠ 0 →
      (Op.scalar (S := D.S) (G := Gate) (std ((k : D.K)⁻¹)) : D.R) * (k : D.R) = 1 := by
    intro k hk
    have hkne : (k : D.K) ≠ 0 := by exact_mod_cast hk
    rw [← op_scalar_natCast_eq k, ← op_scalar_mul,
      show std ((k : D.K)⁻¹) * std (k : D.K) = std ((k : D.K)⁻¹ * (k : D.K)) from
        hyMap₂_std (· * ·) ((k : D.K)⁻¹) (k : D.K),
      inv_mul_cancel₀ hkne]
    exact op_scalar_one
  have hinv2_mul : (Op.scalar (S := D.S) (G := Gate) (std ((2 : D.K)⁻¹)) : D.R) * (2 : D.R) = 1 := by
    simpa using hinv_nat_mul 2 (by norm_num)
  have hinv4_mul : (Op.scalar (S := D.S) (G := Gate) (std ((4 : D.K)⁻¹)) : D.R) * (4 : D.R) = 1 := by
    simpa using hinv_nat_mul 4 (by norm_num)
  have hinv8_mul : (Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) : D.R) * (8 : D.R) = 1 := by
    simpa using hinv_nat_mul 8 (by norm_num)
  have hinv32_mul : (Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) : D.R) * (32 : D.R) = 1 := by
    simpa using hinv_nat_mul 32 (by norm_num)
  have hinv8_4 : (Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) : D.R) * (4 : D.R) =
      Op.scalar (S := D.S) (G := Gate) (std ((2 : D.K)⁻¹)) := by
    have h4eq : (4 : D.R) = ((4 : ℕ) : D.R) := by norm_num
    rw [h4eq, ← op_scalar_natCast_eq 4, ← op_scalar_mul,
      show std ((8 : D.K)⁻¹) * std ((4 : ℕ) : D.K) = std ((8 : D.K)⁻¹ * ((4 : ℕ) : D.K)) from
        hyMap₂_std (· * ·) ((8 : D.K)⁻¹) ((4 : ℕ) : D.K)]
    congr 2; norm_num
  have hinv2_rat : Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) (std ((2 : D.K)⁻¹)) : D.R) := by
    simpa using hrat_inv 2 (by norm_num)
  have hinv4_rat : Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) (std ((4 : D.K)⁻¹)) : D.R) := by
    simpa using hrat_inv 4 (by norm_num)
  have hinv8_rat : Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) : D.R) := by
    simpa using hrat_inv 8 (by norm_num)
  have hinv32_rat : Op.Rat D.n (Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) : D.R) := by
    simpa using hrat_inv 32 (by norm_num)
  have hact_zero : S.tape.act 0 = 0 := by
    have h0 := op_good_zero (S := D.S) (K := D.K) (G := Gate) (n := D.n) (Fits.large D.S (n := D.n))
    have ha := S.tape_valid.act_add (op_rat_of_good h0.1) (op_rat_of_good h0.1)
    rw [zero_add] at ha
    exact add_left_cancel (ha.symm.trans (add_zero _).symm)
  have hX1_eq_two : (S.tape.act (E11 * zOp)).range = X1 := by
    have h1 : (S.tape.act (E11 * zOp)).range ≤ X1 := by
      change (S.tape.act (E11 * zOp)).map ⊤ ≤ (S.tape.act E11).map ⊤
      rw [S.tape_valid.act_mul (op_rat_of_good hE11_good.1) (op_rat_of_good hz_good.1),
        Stage.Obj.Hom.mul_map]
      exact (S.tape.act E11).map_mono le_top
    have h2 : X1 ≤ (S.tape.act (E11 * zOp)).range := by
      have hre : E11 = Op.scalar (S := D.S) (G := Gate) (std ((2 : D.K)⁻¹)) * (E11 * zOp) := by
        rw [hE11_z, ← mul_assoc, hinv2_mul, one_mul]
      change (S.tape.act E11).map ⊤ ≤ (S.tape.act (E11 * zOp)).map ⊤
      conv_lhs => rw [hre]
      rw [S.tape_valid.act_mul hinv2_rat
        (op_rat_of_good (op_good_mul_zero hE11_good.1 hE11_good.2 hz_good.1 hz_good.2).1),
        Stage.Obj.Hom.mul_map]
      have hc : Commute (Op.scalar (S := D.S) (G := Gate) (std ((2 : D.K)⁻¹)) : D.R) (E11 * zOp) :=
        op_scalar_commute _ _
      have hcm : (S.tape.act (Op.scalar (S := D.S) (G := Gate) (std ((2 : D.K)⁻¹)))) *
            (S.tape.act (E11 * zOp)) =
          (S.tape.act (E11 * zOp)) *
            (S.tape.act (Op.scalar (S := D.S) (G := Gate) (std ((2 : D.K)⁻¹)))) := by
        rw [← S.tape_valid.act_mul hinv2_rat
              (op_rat_of_good (op_good_mul_zero hE11_good.1 hE11_good.2 hz_good.1 hz_good.2).1),
            ← S.tape_valid.act_mul
              (op_rat_of_good (op_good_mul_zero hE11_good.1 hE11_good.2 hz_good.1 hz_good.2).1) hinv2_rat,
            hc.eq]
      rw [← Stage.Obj.Hom.mul_map, hcm, Stage.Obj.Hom.mul_map]
      exact (S.tape.act (E11 * zOp)).map_mono le_top
    exact le_antisymm h1 h2
  have hker_Zp : (S.tape.act Zp).ker = Xz := by
    apply le_antisymm
    · intro x hx
      have hz0 : S.tape.act Zp x = 0 := Stage.Obj.Hom.mem_ker.mp hx
      have he : Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * Zp +
          Op.scalar (S := D.S) (G := Gate) (std ((2 : D.K)⁻¹)) * zOp = 1 := by
        calc Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * Zp +
              Op.scalar (S := D.S) (G := Gate) (std ((2 : D.K)⁻¹)) * zOp
            = Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (Zp + (4 : D.R) * zOp) := by
                conv_rhs => rw [mul_add, ← mul_assoc, hinv8_4]
          _ = Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (8 : D.R) := by rw [hZp_add_4z]
          _ = 1 := hinv8_mul
      have hact := congrArg (fun f : Stage.Obj.Hom S.tape.Reg S.tape.Reg => f x)
        (show S.tape.act (Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * Zp) +
              S.tape.act (Op.scalar (S := D.S) (G := Gate) (std ((2 : D.K)⁻¹)) * zOp) = 1 from by
          rw [← S.tape_valid.act_add (op_rat_mul hinv8_rat (op_rat_of_good hZp_good.1))
            (op_rat_mul hinv2_rat (op_rat_of_good hz_good.1)), he, S.tape_valid.act_one])
      rw [Stage.Obj.Hom.add_apply,
        S.tape_valid.act_mul hinv8_rat (op_rat_of_good hZp_good.1),
        S.tape_valid.act_mul hinv2_rat (op_rat_of_good hz_good.1),
        Stage.Obj.Hom.mul_apply, Stage.Obj.Hom.mul_apply, hz0, map_zero, zero_add] at hact
      have hx_eq : x = S.tape.act (Op.scalar (S := D.S) (G := Gate) (std ((2 : D.K)⁻¹))) (S.tape.act zOp x) :=
        hact.symm
      rw [hx_eq,
        show S.tape.act (Op.scalar (S := D.S) (G := Gate) (std ((2 : D.K)⁻¹))) (S.tape.act zOp x) =
          S.tape.act zOp (S.tape.act (Op.scalar (S := D.S) (G := Gate) (std ((2 : D.K)⁻¹))) x) from by
            have := DFunLike.congr_fun
              (show (S.tape.act (Op.scalar (S := D.S) (G := Gate) (std ((2 : D.K)⁻¹)))) * (S.tape.act zOp) =
                    (S.tape.act zOp) * (S.tape.act (Op.scalar (S := D.S) (G := Gate) (std ((2 : D.K)⁻¹)))) from by
                rw [← S.tape_valid.act_mul hinv2_rat (op_rat_of_good hz_good.1),
                    ← S.tape_valid.act_mul (op_rat_of_good hz_good.1) hinv2_rat,
                    (op_scalar_commute _ zOp).eq]) x
            exact this]
      exact Stage.Obj.Hom.mem_range.mpr ⟨_, rfl⟩
    · intro x hx
      obtain ⟨y, rfl⟩ := Stage.Obj.Hom.mem_range.mp hx
      apply Stage.Obj.Hom.mem_ker.mpr
      have hm := DFunLike.congr_fun
        (S.tape_valid.act_mul (op_rat_of_good hZp_good.1) (op_rat_of_good hz_good.1)) y
      rw [hZp_mul_z, hact_zero] at hm
      exact hm.symm
  have hht_Xz : S.tape.ht Xz = 0 ∧ S.tape.ht Xp = 0 := by
    have hdg := S.tape_valid.deg_grade hZp_good.1 (B := []) (by simp [History.On]) S.tape.small_top S.tape.small_bot
    simp only [hZp_good.2, zero_mul, add_zero, Stage.Obj.Hom.map_top, sup_bot_eq, top_inf_eq,
      Stage.Obj.Hom.comap_bot, hker_Zp, S.tape.deg_bot, S.tape.deg_nil, S.tape.ht_top, neg_zero] at hdg
    have h1 := hSmall_Xz.ht_nonneg
    have h2 := hSmall_Xp.ht_nonneg
    exact ⟨by linarith, by linarith⟩
  have hker_E11_Xz : Xz ⊓ (S.tape.act E11).ker = X2 := by
    apply le_antisymm
    · intro x ⟨hxz, hxe⟩
      have he0 : S.tape.act E11 x = 0 := Stage.Obj.Hom.mem_ker.mp hxe
      have he : Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (E11 + E22) * zOp = zOp := by
        calc Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (E11 + E22) * zOp
            = Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * ((4 : D.R) * zOp) * zOp := by
                rw [hE11_add_E22]
          _ = (Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (4 : D.R)) * (zOp * zOp) := by
                noncomm_ring
          _ = Op.scalar (S := D.S) (G := Gate) (std ((2 : D.K)⁻¹)) * (zOp + zOp) := by
                rw [hinv8_4, hz_sq]
          _ = (Op.scalar (S := D.S) (G := Gate) (std ((2 : D.K)⁻¹)) * (2 : D.R)) * zOp := by
                noncomm_ring
          _ = zOp := by rw [hinv2_mul, one_mul]
      obtain ⟨y, rfl⟩ := Stage.Obj.Hom.mem_range.mp hxz
      have hact_lhs : S.tape.act (Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (E11 + E22) * zOp) y =
          S.tape.act (Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹))) (S.tape.act E22 (S.tape.act zOp y)) := by
        rw [mul_assoc, S.tape_valid.act_mul hinv8_rat
          (op_rat_mul (op_rat_add (op_rat_of_good hE11_good.1) (op_rat_of_good hE22_good.1)) (op_rat_of_good hz_good.1)),
          Stage.Obj.Hom.mul_apply,
          S.tape_valid.act_mul (op_rat_add (op_rat_of_good hE11_good.1) (op_rat_of_good hE22_good.1)) (op_rat_of_good hz_good.1),
          Stage.Obj.Hom.mul_apply,
          S.tape_valid.act_add (op_rat_of_good hE11_good.1) (op_rat_of_good hE22_good.1),
          Stage.Obj.Hom.add_apply, he0, zero_add]
      have hx_eq : S.tape.act zOp y =
          S.tape.act (Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹))) (S.tape.act E22 (S.tape.act zOp y)) := by
        have h1 : S.tape.act zOp y =
            S.tape.act (Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (E11 + E22) * zOp) y :=
          congrArg (fun f => f y) (congrArg S.tape.act he.symm)
        exact h1.trans hact_lhs
      rw [hx_eq]
      have hm := DFunLike.congr_fun
        (S.tape_valid.act_mul (op_rat_of_good hE22_good.1)
          (op_rat_mul hinv8_rat (op_rat_of_good hz_good.1))) y
      exact Stage.Obj.Hom.mem_range.mpr ⟨_, by
        have c2 := (op_scalar_commute (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) E22).eq
        rw [show E22 * (Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * zOp) =
            Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (E22 * zOp) by rw [← mul_assoc, ← c2, mul_assoc]] at hm
        rw [S.tape_valid.act_mul hinv8_rat
          (op_rat_mul (op_rat_of_good hE22_good.1) (op_rat_of_good hz_good.1)),
          S.tape_valid.act_mul (op_rat_of_good hE22_good.1) (op_rat_of_good hz_good.1),
          Stage.Obj.Hom.mul_apply, Stage.Obj.Hom.mul_apply, Stage.Obj.Hom.mul_apply] at hm
        exact hm.symm⟩
    · intro x hx
      obtain ⟨y, rfl⟩ := Stage.Obj.Hom.mem_range.mp hx
      refine ⟨?_, ?_⟩
      · have hre : E22 = Op.scalar (S := D.S) (G := Gate) (std ((2 : D.K)⁻¹)) * (zOp * E22) := by
          have hzE22 : zOp * E22 = (2 : D.R) * E22 := by
            dsimp [E22]
            have h1 : zOp * (zOp + zOp - (aOp + aOp)) = (2 : D.R) * (zOp * zOp - zOp * aOp) := by noncomm_ring
            rw [h1, hz_sq, hza]
          rw [hzE22, ← mul_assoc, hinv2_mul, one_mul]
        have hm := DFunLike.congr_fun
          (S.tape_valid.act_mul (op_rat_of_good hz_good.1)
            (op_rat_mul hinv2_rat (op_rat_of_good hE22_good.1))) y
        have hcomm : zOp * (Op.scalar (S := D.S) (G := Gate) (std ((2 : D.K)⁻¹)) * E22) = E22 := by
          rw [← mul_assoc, ← (op_scalar_commute (S := D.S) (G := Gate) (std ((2 : D.K)⁻¹)) zOp).eq, mul_assoc]
          exact hre.symm
        rw [hcomm, Stage.Obj.Hom.mul_apply] at hm
        exact Stage.Obj.Hom.mem_range.mpr ⟨_, hm.symm⟩
      · apply Stage.Obj.Hom.mem_ker.mpr
        have hm := DFunLike.congr_fun
          (S.tape_valid.act_mul (op_rat_of_good hE11_good.1) (op_rat_of_good hE22_good.1)) y
        rw [hE11_E22, hact_zero, Stage.Obj.Hom.mul_apply] at hm
        exact hm.symm
  have hht_X1 : S.tape.ht X1 = 0 ∧ S.tape.ht X2 = 0 := by
    have hdg := S.tape_valid.deg_grade hE11_good.1 (B := []) (by simp [History.On]) hSmall_Xz S.tape.small_bot
    simp only [hE11_good.2, zero_mul, add_zero, Stage.Obj.Hom.comap_bot, sup_bot_eq,
      S.tape.deg_bot, S.tape.deg_nil, hht_Xz.1, neg_zero] at hdg
    rw [hker_E11_Xz] at hdg
    have hmap_eq : (S.tape.act E11).map Xz = X1 := by
      change (S.tape.act E11).map ((S.tape.act zOp).map ⊤) = X1
      rw [← Stage.Obj.Hom.mul_map,
        ← S.tape_valid.act_mul (op_rat_of_good hE11_good.1) (op_rat_of_good hz_good.1)]
      exact hX1_eq_two
    rw [hmap_eq] at hdg
    have h1 := hFine_X1.small.ht_nonneg
    have h2 := hSmall_X2.ht_nonneg
    exact ⟨by linarith, by linarith⟩
  have hCheap_X1 : S.tape.Cheap X1 := ⟨hFine_X1.small, hht_X1.1⟩
  have hlen_X1_pos : 0 < len X1 := by
    have hz_pos : 0 < len Xz := by
      by_contra hle
      have h0 : len Xz = 0 := le_antisymm (le_of_not_gt hle) (Stage.Obj.Cut.len_nonneg _)
      have hbot : Xz = ⊥ := (eq_of_len_eq (bot_le : (⊥ : S.tape.Cut) ≤ Xz) (by rw [Stage.Obj.Cut.len_bot, h0])).symm
      have hact0 : S.tape.act zOp = 0 := by
        apply Stage.Obj.Hom.ext; intro x
        exact Stage.Obj.Cut.mem_bot.mp (hbot ▸ Stage.Obj.Hom.mem_range.mpr ⟨x, rfl⟩)
      have hact_eq : S.tape.act (Op.gate (gR * gR)) = 1 := by
        have hsub := S.tape_valid.act_add (op_rat_of_good hz_good.1) (op_rat_of_good (op_good_gate_of_fits (D := D) (gR * gR)).1)
        have hadd : zOp + Op.gate (gR * gR) = 1 := by dsimp [zOp]; abel
        rw [hadd, S.tape_valid.act_one, hact0, zero_add] at hsub
        exact hsub.symm
      have hmot1 : M0.meter.action (gR * gR) = 1 := by
        rw [M0.action]
        apply RIso.ext; intro X
        apply Subtype.ext
        change (S.motion (gR * gR) X).val = X.val
        rw [S.coe_motion, Tape.motion_apply, hact_eq, Stage.Obj.Hom.one_map]
      have hd := M0.meter.pos {0} {2} (gR * gR) gR2_agree
      have hga1 : gateAct M0.meter.action (gR * gR) (M0.meter.dial (ones {0})) = M0.meter.dial (ones {0}) := by
        change push (M0.meter.action (gR * gR)) (M0.meter.dial (ones {0})) = M0.meter.dial (ones {0})
        rw [hmot1]
        change assemble (FoldedSqFixed.State S) (cut (M0.meter.dial (ones {0}))) = M0.meter.dial (ones {0})
        unfold assemble
        have hfil := isFil_cut (M0.meter.dial (ones {0}))
        rw [dite_eq_left hfil]
        have hcut := (exists_cut _ hfil).choose_spec
        exact le_antisymm (le_iff_cut.mpr fun t => (congrFun hcut t).le)
          (le_iff_cut.mpr fun t => (congrFun hcut t).ge)
      rw [hga1] at hd
      have hdist := M0.meter.dial_dist_sq (ones {0}) (ones {2})
      rw [hd, dist_self, S.rate_state, one_mul] at hdist
      have hvar_pos : 0 < varianceBits (ones {0} - ones {2}) := by
        unfold varianceBits
        apply mul_pos (Real.log_pos (by norm_num))
        have hsupp0 : (0 : ℕ) ∈ (ones {0} - ones {2}).support := by
          rw [Finsupp.mem_support_iff]
          simp [ones]
        have hval0 : (ones {0} - ones {2}) 0 = 1 := by simp [ones]
        calc (0 : ℝ) < ((ones {0} - ones {2}) 0) ^ 2 := by rw [hval0]; norm_num
          _ ≤ ∑ i ∈ (ones {0} - ones {2}).support, ((ones {0} - ones {2}) i) ^ 2 :=
            Finset.single_le_sum (fun i _ => sq_nonneg _) hsupp0
      linarith
    have hXz_le : Xz ≤ X1 ⊔ X2 := by
      intro x hx
      obtain ⟨y, rfl⟩ := Stage.Obj.Hom.mem_range.mp hx
      have hre : zOp = Op.scalar (S := D.S) (G := Gate) (std ((4 : D.K)⁻¹)) * (E11 + E22) := by
        rw [hE11_add_E22, ← mul_assoc, hinv4_mul, one_mul]
      have hm := DFunLike.congr_fun
        (S.tape_valid.act_mul hinv4_rat
          (op_rat_add (op_rat_of_good hE11_good.1) (op_rat_of_good hE22_good.1))) y
      rw [← hre, Stage.Obj.Hom.mul_apply,
        S.tape_valid.act_add (op_rat_of_good hE11_good.1) (op_rat_of_good hE22_good.1),
        Stage.Obj.Hom.add_apply, map_add] at hm
      rw [hm]
      have hc1 := DFunLike.congr_fun
        (show (S.tape.act (Op.scalar (S := D.S) (G := Gate) (std ((4 : D.K)⁻¹)))) * (S.tape.act E11) =
              (S.tape.act E11) * (S.tape.act (Op.scalar (S := D.S) (G := Gate) (std ((4 : D.K)⁻¹)))) from by
          rw [← S.tape_valid.act_mul hinv4_rat (op_rat_of_good hE11_good.1),
              ← S.tape_valid.act_mul (op_rat_of_good hE11_good.1) hinv4_rat,
              (op_scalar_commute _ E11).eq]) y
      have hc2 := DFunLike.congr_fun
        (show (S.tape.act (Op.scalar (S := D.S) (G := Gate) (std ((4 : D.K)⁻¹)))) * (S.tape.act E22) =
              (S.tape.act E22) * (S.tape.act (Op.scalar (S := D.S) (G := Gate) (std ((4 : D.K)⁻¹)))) from by
          rw [← S.tape_valid.act_mul hinv4_rat (op_rat_of_good hE22_good.1),
              ← S.tape_valid.act_mul (op_rat_of_good hE22_good.1) hinv4_rat,
              (op_scalar_commute _ E22).eq]) y
      exact Stage.Obj.Cut.mem_sup.mpr ⟨_, Stage.Obj.Hom.mem_range.mpr ⟨_, hc1.symm⟩,
        _, Stage.Obj.Hom.mem_range.mpr ⟨_, hc2.symm⟩, rfl⟩
    have hX2_le_X1 : len X2 ≤ len X1 := by
      have hre : E22 = Op.scalar (S := D.S) (G := Gate) (std ((4 : D.K)⁻¹)) * (bOp * (E11 * bOp)) := by
        rw [← mul_assoc bOp E11 bOp, hb_E11, mul_assoc E22 bOp bOp, hb_sq]
        have h1 : E22 * (zOp + zOp) = (2 : D.R) * (E22 * zOp) := by noncomm_ring
        rw [h1, hE22_z,
          show (2 : D.R) * ((2 : D.R) * E22) = (4 : D.R) * E22 by noncomm_ring,
          ← mul_assoc, hinv4_mul, one_mul]
      have h1 : len X2 = len (S.tape.act (Op.scalar (S := D.S) (G := Gate) (std ((4 : D.K)⁻¹)) * (bOp * (E11 * bOp)))).range :=
        congrArg (fun f : D.R => len (S.tape.act f).range) hre
      rw [h1, S.tape_valid.act_mul hinv4_rat
          (op_rat_mul (op_rat_of_good hb_good.1) (op_rat_mul (op_rat_of_good hE11_good.1) (op_rat_of_good hb_good.1))),
        Stage.Obj.Hom.range, Stage.Obj.Hom.mul_map]
      refine (Stage.Obj.Hom.len_map_le _ _).trans ?_
      rw [S.tape_valid.act_mul (op_rat_of_good hb_good.1)
          (op_rat_mul (op_rat_of_good hE11_good.1) (op_rat_of_good hb_good.1)),
        Stage.Obj.Hom.mul_map]
      refine (Stage.Obj.Hom.len_map_le _ _).trans ?_
      rw [S.tape_valid.act_mul (op_rat_of_good hE11_good.1) (op_rat_of_good hb_good.1),
        Stage.Obj.Hom.mul_map]
      exact len_mono ((S.tape.act E11).map_mono le_top)
    have hsup_le : len (X1 ⊔ X2) ≤ len X1 + len X2 := by
      rw [← len_val]; exact le_add_of_nonneg_left (Stage.Obj.Cut.len_nonneg _)
    linarith [len_mono hXz_le]
  have hcomm_pure_g4 : ∀ f : D.R, Op.Pure f →
      Commute f zOp ∧ Commute f aOp ∧ Commute f bOp ∧ Commute f E11 := by
    intro f hf
    have hcg := fun g => commute_pure_of_gate hf g
    have hz : Commute f zOp := by
      change f * (1 - Op.gate (gR * gR)) = (1 - Op.gate (gR * gR)) * f
      rw [mul_sub, sub_mul, mul_one, one_mul, (hcg (gR * gR)).eq]
    have ha : Commute f aOp := hz.mul_right (hcg gS)
    have hb : Commute f bOp := hz.mul_right (hcg (gR * gS))
    have hE : Commute f E11 := (hz.add_right hz).add_right (ha.add_right ha)
    exact ⟨hz, ha, hb, hE⟩
  have hcomm_shift_g4 : ∀ g : Gate,
      Commute (Op.gate (shiftGate g) : D.R) zOp ∧
      Commute (Op.gate (shiftGate g) : D.R) aOp ∧
      Commute (Op.gate (shiftGate g) : D.R) bOp ∧
      Commute (Op.gate (shiftGate g) : D.R) E11 := by
    intro g
    have hcR : Commute (Op.gate (shiftGate g) : D.R) (Op.gate gR) := by
      show Op.gate (shiftGate g) * Op.gate gR = Op.gate gR * Op.gate (shiftGate g)
      rw [hmul_g, hmul_g, shiftGate_comm_gR]
    have hcS : Commute (Op.gate (shiftGate g) : D.R) (Op.gate gS) := by
      show Op.gate (shiftGate g) * Op.gate gS = Op.gate gS * Op.gate (shiftGate g)
      rw [hmul_g, hmul_g, shiftGate_comm_gS]
    have hcR2 : Commute (Op.gate (shiftGate g) : D.R) (Op.gate (gR * gR)) := by
      rw [← hmul_g]; exact hcR.mul_right hcR
    have hcRS : Commute (Op.gate (shiftGate g) : D.R) (Op.gate (gR * gS)) := by
      rw [← hmul_g]; exact hcR.mul_right hcS
    have hz : Commute (Op.gate (shiftGate g) : D.R) zOp := by
      change Op.gate (shiftGate g) * (1 - Op.gate (gR * gR)) = (1 - Op.gate (gR * gR)) * Op.gate (shiftGate g)
      rw [mul_sub, sub_mul, mul_one, one_mul, hcR2.eq]
    have ha : Commute (Op.gate (shiftGate g) : D.R) aOp := hz.mul_right hcS
    have hb : Commute (Op.gate (shiftGate g) : D.R) bOp := hz.mul_right hcRS
    have hE : Commute (Op.gate (shiftGate g) : D.R) E11 := (hz.add_right hz).add_right (ha.add_right ha)
    exact ⟨hz, ha, hb, hE⟩
  have hSp_X1 : S.tape.Sp X1 :=
    tape_sp_of_commute_pure (op_rat_of_good hE11_good.1) (fun f hf => (hcomm_pure_g4 f hf).2.2.2)
  have hSt_X1 : ∀ g : Gate, S.tape.Stable (Op.gate (shiftGate g)) X1 :=
    fun g => tape_stable_of_commute (op_rat_of_good hE11_good.1)
      (op_rat_of_good (op_good_gate_of_fits (D := D) (shiftGate g)).1) (hcomm_shift_g4 g).2.2.2
  have hcrt_aux : ∀ (p : Nat.Primes) (w1 w2 : VPlace D.K p), w1 ≠ w2 →
      ∀ n : ℕ, ∃ B : D.R, OpScalar B ∧ Op.Good D.n B ∧ Op.cost D.n B ≤ (n + 1 : ℝ) ∧
        Op.DivAt D.n (VPlaceRep w1) (n + 1 : ℝ) (1 - B) ∧
        Op.DivAt D.n (VPlaceRep w2) (n + 1 : ℝ) B := by
    intro p w1 w2 hne n
    obtain ⟨B, hBsc, hBg, hBc, h1, h2⟩ :=
      op_crt_one (S := D.S) (K := D.K) (G := Gate) (n := D.n) (p := p)
        (VPlaceRep w1) (d := (n + 1 : ℝ)) (by positivity)
    refine ⟨B, hBsc, hBg, hBc, h1, h2 (VPlaceRep w2) ?_⟩
    rw [vplace_mk_rep, vplace_mk_rep]
    exact hne.symm
  have hcrt : ∀ n : ℕ, ∃ B : D.R, OpScalar B ∧ Op.Good D.n B ∧ Op.cost D.n B ≤ (n + 1 : ℝ) ∧
      Op.DivAt D.n (VPlaceRep u1.2) (n + 1 : ℝ) (1 - B) ∧
      Op.DivAt D.n (VPlaceRep u2.2) (n + 1 : ℝ) B := by
    intro n
    have hq12 : u2.1 = u1.1 := hu2_fst.trans hu1_fst.symm
    rcases u1 with ⟨q1, v1_pl⟩
    rcases u2 with ⟨q2, v2_pl⟩
    dsimp at hq12 ⊢
    cases hq12
    have hne : v1_pl ≠ v2_pl := fun e => hu_ne (congrArg (Sigma.mk q1) e)
    exact hcrt_aux q1 v1_pl v2_pl hne n
  choose Bn hBn_sc hBn_good hBn_cost hBn_div1 hBn_div2 using hcrt
  let Tn : ℕ → D.R := fun n => Bn n * E11 + (1 - Bn n) * E21
  have h1mB_good : ∀ n, Op.Good D.n (1 - Bn n) :=
    fun n => (op_good_sub op_good_one_of_fits.1 (hBn_good n)).1
  have hTn_good : ∀ n, Op.Good D.n (Tn n) :=
    fun n => (op_good_add (op_good_mul (hBn_good n) hE11_good.1).1
      (op_good_mul (h1mB_good n) hE21_good.1).1).1
  let Yn : ℕ → S.tape.Cut := fun n => (S.tape.act (Tn n)).range
  let mn : ℕ → Move D.K S.tape.Cut := fun n => ⟨u1, (n + 1 : ℝ), by positivity, Yn n⟩
  have hdeg_zero : ∀ n : ℕ, S.tape.deg [mn n] X1 = 0 := by
    intro n
    let d : ℝ := (n + 1 : ℝ)
    have hd_pos : 0 < d := by positivity
    let m0 : Move D.K S.tape.Cut := ⟨u1, d, hd_pos.le, ⊥⟩
    have hsol_le : ∀ w, S.tape.sol [m0] w ≤ S.tape.sol [mn n] w := fun w =>
      sol_mono_of_lat_le (fun v => by
        by_cases hv : v = u1
        · subst hv
          rw [S.tape.lat_cons_self m0 [], S.tape.lat_cons_self (mn n) []]
          exact Tower.Sub.move_mono
            (S.tape_valid.red_mono v S.tape.adm_bot (S.tie.adm (fine_act_range S (hTn_good n)).good) bot_le)
            d le_rfl
        · rw [S.tape.lat_cons_of_ne (Ne.symm hv) [], S.tape.lat_cons_of_ne (Ne.symm hv) []]) w
    have hdiv_pow : Op.DivAt D.n (VPlaceRep m0.v.2) d (scriptPow D q d) := by
      unfold Op.DivAt scriptPow
      have hq_eq : (Op.qpow D.n m0.v.1 (-d) * Op.qpow D.n q d : D.R) = 1 := by
        rw [show m0.v.1 = q from hu1_fst, ← op_qpow_add, neg_add_cancel, op_qpow_zero]
      rw [hq_eq]
      exact op_integralAt_one _
    have hker_le_sol : ∀ W : ℝ, d ≤ W → (S.tape.digit q d W).ker ≤ S.tape.sol [mn n] W := by
      intro W hW
      rw [S.tape_valid.digit_ker q hd_pos.le W]
      have hsh := S.tape_valid.sol_shift m0 [] (op_good_qpow (S := D.S) (K := D.K) (G := Gate) q hd_pos.le).1
        (script_scalar_pow D q d) hdiv_pow (w := W - d) (w' := W)
        (script_wc_pow q hd_pos.le (by linarith))
      rw [S.tape_valid.sol_nil, Pi.top_apply, Stage.Obj.Hom.map_top] at hsh
      exact hsh.trans (hsol_le W)
    have hsol_iff : ∀ w : ℝ, d ≤ w → ∀ x : (S.V w).obj,
        S.tape.digit q d w x ∈ S.tape.sol [mn n] d → x ∈ S.tape.sol [mn n] w := by
      intro w hw x hx
      let x' := S.send 1 d w (S.tape.digit q d w x)
      have hx'_mem : x' ∈ S.tape.sol [mn n] w := by
        have hpr := S.tape_valid.prefixClosed_sol [mn n] hw
        rw [← hpr] at hx
        exact Stage.Obj.Hom.mem_comap.mp hx
      have hdiff : x - x' ∈ (S.tape.digit q d w).ker := by
        apply Stage.Obj.Hom.mem_ker.mpr
        rw [map_sub]
        have hpr := DFunLike.congr_fun (S.tape_valid.digit_prefix q d hw) (S.tape.digit q d w x)
        rw [S.tape_valid.digit_self q d] at hpr
        change S.tape.digit q d w (S.send 1 d w (S.tape.digit q d w x)) = S.tape.digit q d w x at hpr
        change S.tape.digit q d w x - S.tape.digit q d w (S.send 1 d w (S.tape.digit q d w x)) = 0
        rw [hpr, sub_self]
      have hdiff_mem := hker_le_sol w hw hdiff
      simpa using (S.tape.sol [mn n] w).add_mem hdiff_mem hx'_mem
    have ⟨hd_one, hd_add, hd_mul⟩ := tape_digAct_laws (S := S.toSquare) q d
    have hd_sub : ∀ f g : D.R, Op.Good D.n f → Op.Good D.n g →
        S.tape.digAct q d (f - g) = S.tape.digAct q d f - S.tape.digAct q d g := by
      intro f g hf hg
      have h := hd_add (f - g) g (op_good_sub hf hg).1 hg
      rw [sub_add_cancel] at h
      exact eq_sub_of_add_eq h.symm
    have h1mB_range : (S.tape.digAct q d (1 - Bn n)).range ≤ S.tape.sol [mn n] d := by
      intro y hy
      obtain ⟨x, rfl⟩ := Stage.Obj.Hom.mem_range.mp hy
      let W := d + Op.cost D.n (1 - Bn n)
      have hW : d ≤ W := le_add_of_nonneg_right (op_cost_nonneg (Fits.large D.S (n := D.n)) (h1mB_good n))
      have hsh := S.tape_valid.sol_shift m0 [] (h1mB_good n)
        (by obtain ⟨z, hz⟩ := hBn_sc n; exact ⟨1 - z, by rw [OpAlg.scalar_sub, OpAlg.scalar_one, hz]⟩)
        (hBn_div1 n) (w := d) (w' := W) le_rfl
      rw [S.tape_valid.sol_nil, Pi.top_apply, Stage.Obj.Hom.map_top] at hsh
      have hmem : S.send (1 - Bn n) d W x ∈ S.tape.sol [mn n] W :=
        (hsh.trans (hsol_le W)) (Stage.Obj.Hom.mem_range.mpr ⟨x, rfl⟩)
      let x' := S.send 1 d W (S.tape.digAct q d (1 - Bn n) x)
      have hda := DFunLike.congr_fun (S.tape_valid.digit_act q d (h1mB_good n) (w := d) (w' := W) le_rfl) x
      rw [S.tape_valid.digit_self q d] at hda
      change S.tape.digit q d W (S.send (1 - Bn n) d W x) = S.tape.digAct q d (1 - Bn n) x at hda
      have hdiff : S.send (1 - Bn n) d W x - x' ∈ (S.tape.digit q d W).ker := by
        apply Stage.Obj.Hom.mem_ker.mpr
        rw [map_sub]
        have hpr := DFunLike.congr_fun (S.tape_valid.digit_prefix q d hW) (S.tape.digAct q d (1 - Bn n) x)
        rw [S.tape_valid.digit_self q d] at hpr
        change S.tape.digit q d W (S.send 1 d W (S.tape.digAct q d (1 - Bn n) x)) = S.tape.digAct q d (1 - Bn n) x at hpr
        change S.tape.digit q d W (S.send (1 - Bn n) d W x) -
          S.tape.digit q d W (S.send 1 d W (S.tape.digAct q d (1 - Bn n) x)) = 0
        rw [hda, hpr, sub_self]
      have hx'_mem : x' ∈ S.tape.sol [mn n] W := by
        simpa using (S.tape.sol [mn n] W).sub_mem hmem (hker_le_sol W hW hdiff)
      have hpr := S.tape_valid.prefixClosed_sol [mn n] hW
      rw [← hpr]
      exact Stage.Obj.Hom.mem_comap.mpr hx'_mem
    have hread_Yn : S.tape.read q d (Yn n) ≤ S.tape.sol [mn n] d := by
      have hSmall_Yn : S.tape.Small (Yn n) := (fine_act_range S (hTn_good n)).small
      rw [S.tape_valid.read_sat q d hSmall_Yn]
      refine iSup_le fun w => ?_
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Stage.Obj.Hom.mem_map.mp hy
      have hxw : x ∈ S.tape.sol [mn n] w := by
        have htop_mem : x ∈ S.tape.sol [] w := by rw [S.tape_valid.sol_nil]; trivial
        exact (S.tape_valid.sol_cons (m := mn n) hSmall_Yn [] w) ⟨htop_mem, hx⟩
      have hW : d ≤ max w d := le_max_right w d
      let xW := S.send 1 w (max w d) x
      have hxW_sol : xW ∈ S.tape.sol [mn n] (max w d) := by
        have hpr := S.tape_valid.prefixClosed_sol [mn n] (le_max_left w d)
        rw [← hpr] at hxw
        exact Stage.Obj.Hom.mem_comap.mp hxw
      have hdig_eq : S.tape.digit q d w x = S.tape.digit q d (max w d) xW :=
        (DFunLike.congr_fun (S.tape_valid.digit_prefix q d (le_max_left w d)) x).symm
      rw [hdig_eq]
      let x' := S.send 1 d (max w d) (S.tape.digit q d (max w d) xW)
      have hdiff : xW - x' ∈ (S.tape.digit q d (max w d)).ker := by
        apply Stage.Obj.Hom.mem_ker.mpr
        rw [map_sub]
        have hpr := DFunLike.congr_fun (S.tape_valid.digit_prefix q d hW) (S.tape.digit q d (max w d) xW)
        rw [S.tape_valid.digit_self q d] at hpr
        change S.tape.digit q d (max w d) (S.send 1 d (max w d) (S.tape.digit q d (max w d) xW)) = S.tape.digit q d (max w d) xW at hpr
        change S.tape.digit q d (max w d) xW -
          S.tape.digit q d (max w d) (S.send 1 d (max w d) (S.tape.digit q d (max w d) xW)) = 0
        rw [hpr, sub_self]
      have hx'_mem : x' ∈ S.tape.sol [mn n] (max w d) := by
        simpa using (S.tape.sol [mn n] (max w d)).sub_mem hxW_sol (hker_le_sol (max w d) hW hdiff)
      have hpr := S.tape_valid.prefixClosed_sol [mn n] hW
      rw [← hpr]
      exact Stage.Obj.Hom.mem_comap.mpr hx'_mem
    let Fn : D.R := Bn n + (1 - Bn n) * bOp
    have hFn_good : Op.Good D.n Fn :=
      (op_good_add (hBn_good n) (op_good_mul (h1mB_good n) hb_good.1).1).1
    have hFn_E11 : Fn * E11 = Tn n := by
      dsimp [Fn, Tn, E21]; rw [add_mul, mul_assoc]
    have hread_X1 : S.tape.read q d X1 ≤ S.tape.sol [mn n] d := by
      have hmap_Fn : (S.tape.act Fn).map X1 ≤ Yn n := by
        change (S.tape.act Fn).map ((S.tape.act E11).map ⊤) ≤ (S.tape.act (Tn n)).map ⊤
        rw [← Stage.Obj.Hom.mul_map,
          ← S.tape_valid.act_mul (op_rat_of_good hFn_good) (op_rat_of_good hE11_good.1),
          hFn_E11]
      have hr1 := (S.tape_valid.read_map q d hFn_good hFine_X1.small.adm
        (fine_act_range S (hTn_good n)).small.adm hmap_Fn).trans hread_Yn
      intro z hz
      have h1 : S.tape.digAct q d Fn z ∈ S.tape.sol [mn n] d :=
        hr1 (Stage.Obj.Hom.mem_map.mpr ⟨z, hz, rfl⟩)
      have h1mFn : 1 - Fn = (1 - Bn n) * (1 - bOp) := by dsimp [Fn]; noncomm_ring
      have h2 : S.tape.digAct q d (1 - Fn) z ∈ S.tape.sol [mn n] d := by
        rw [h1mFn, hd_mul (1 - Bn n) (1 - bOp) (h1mB_good n)
          (op_good_sub op_good_one_of_fits.1 hb_good.1).1, Stage.Obj.Hom.comp_apply]
        exact h1mB_range (Stage.Obj.Hom.mem_range.mpr ⟨_, rfl⟩)
      have hsum : S.tape.digAct q d Fn z + S.tape.digAct q d (1 - Fn) z = z := by
        rw [hd_sub 1 Fn op_good_one_of_fits.1 hFn_good, hd_one, Stage.Obj.Hom.sub_apply]
        change S.tape.digAct q d Fn z + (z - S.tape.digAct q d Fn z) = z
        abel
      rw [← hsum]
      exact (S.tape.sol [mn n] d).add_mem h1 h2
    have hsec_eq : ∀ w : ℝ, d ≤ w → len (S.tape.sec [mn n] X1 w) - w * len X1 = 0 := by
      intro w hw
      have hsat_le : S.tape.sat X1 w ≤ S.tape.sol [mn n] w := by
        intro x hx
        have hmem_read : S.tape.digit q d w x ∈ S.tape.read q d X1 := by
          rw [S.tape_valid.read_sat q d hFine_X1.small]
          exact le_iSup (fun u => (S.tape.digit q d u).map (S.tape.sat X1 u)) w
            (Stage.Obj.Hom.mem_map.mpr ⟨x, hx, rfl⟩)
        exact hsol_iff w hw x (hread_X1 hmem_read)
      have hsec : S.tape.sec [mn n] X1 w = S.tape.sat X1 w :=
        inf_eq_right.mpr hsat_le
      rw [hsec]
      have hle : len (S.tape.sat X1 w) ≤ w * len X1 :=
        (S.tape_valid.len_le_generic (S.tape_valid.module_sat X1) (hd_pos.le.trans hw)).trans
          (mul_le_mul_of_nonneg_left (len_mono (S.tape_valid.generic_sat_le X1)) (hd_pos.le.trans hw))
      have hge : w * len X1 ≤ len (S.tape.sat X1 w) := by
        have hh := hFine_X1.small.defect_le w
        rw [hht_X1.1] at hh
        change w * len X1 - len (S.tape.sat X1 w) ≤ 0 at hh
        linarith
      linarith
    exact tendsto_nhds_unique (S.tape_valid.sec_growth [mn n] hFine_X1.small)
      (tendsto_const_nhds.congr' ((eventually_ge_atTop d).mono fun w hw => (hsec_eq w hw).symm))
  let hbn : ∀ n : ℕ, BinFixed S := fun n =>
    { H := [mn n]
      lo := ⊥
      hi := X1
      a := 0
      δ := 0
      valid :=
        { active := fun m hm => by
            simp only [List.mem_singleton] at hm
            subst hm
            change Unram D.K u1.1
            rw [hu1_fst]; exact hq_unram
          fine := fun m hm => by
            simp only [List.mem_singleton] at hm
            subst hm
            exact fine_act_range S (hTn_good n) }
      fine_lo := ⟨S.tie.bot, S.tape.small_bot⟩
      fine_hi := hFine_X1
      le := bot_le
      a_nonneg := le_rfl
      δ_nonneg := le_rfl
      opt_lo := S.tape.opt_bot [mn n]
      opt_hi := by
        refine ⟨hFine_X1.small, ?_⟩
        rw [hdeg_zero n, zero_add, zero_add, zero_mul]
        have hbot_opt := (S.tape.opt_bot [mn n]).2
        rw [S.tape.deg_bot, zero_mul, add_zero] at hbot_opt
        exact hbot_opt
      sp := by
        intro m hm
        have he : m = mn n := by simpa using hm
        subst he
        refine tape_sp_of_commute_pure (op_rat_of_good (hTn_good n)) fun f hf => ?_
        obtain ⟨_, _, _, hE⟩ := hcomm_pure_g4 f hf
        have hcB : Commute f (Bn n) := by
          obtain ⟨z, hz⟩ := hBn_sc n
          rw [hz]; exact (op_scalar_commute z f).symm
        have hc1B : Commute f (1 - Bn n) := by
          change f * (1 - Bn n) = (1 - Bn n) * f
          rw [mul_sub, sub_mul, mul_one, one_mul, hcB.eq]
        have hcE21 : Commute f E21 := (hcomm_pure_g4 f hf).2.2.1.mul_right hE
        exact (hcB.mul_right hE).add_right (hc1B.mul_right hcE21)
      sp_lo := S.tape.sp_bot
      sp_hi := hSp_X1 }
  let P : PackFixed D :=
    { S := fun _ => S
      J := fun _ => Unit
      finite := fun _ => inferInstance
      bin := fun n _ => hbn n
      e := shiftGate
      respects := fun n _ =>
        { inj := shiftGate_inj
          stable := fun g m hm => by
            dsimp only [hbn] at hm
            have he : m = mn n := by simpa using hm
            subst he
            refine tape_stable_of_commute (op_rat_of_good (hTn_good n))
              (op_rat_of_good (op_good_gate_of_fits (D := D) (shiftGate g)).1) ?_
            obtain ⟨_, _, hcB, hcE⟩ := hcomm_shift_g4 g
            have hcB' : Commute (Op.gate (shiftGate g) : D.R) (Bn n) := by
              obtain ⟨z, hz⟩ := hBn_sc n
              rw [hz]; exact (op_scalar_commute z _).symm
            have hc1B : Commute (Op.gate (shiftGate g) : D.R) (1 - Bn n) := by
              change Op.gate (shiftGate g) * (1 - Bn n) = (1 - Bn n) * Op.gate (shiftGate g)
              rw [mul_sub, sub_mul, mul_one, one_mul, hcB'.eq]
            have hcE21 : Commute (Op.gate (shiftGate g) : D.R) E21 := hcB.mul_right hcE
            exact (hcB'.mul_right hcE).add_right (hc1B.mul_right hcE21)
          stable_lo := fun g => by
            dsimp only [hbn]
            change (S.tape.act (Op.gate (shiftGate g))).map ⊥ ≤ ⊥
            rw [Stage.Obj.Hom.map_bot]
          stable_hi := by
            dsimp only [hbn]
            exact hSt_X1 }
      m := len X1
      pos := hlen_X1_pos
      mass := by
        convert tendsto_const_nhds (x := len X1) using 1
        ext n
        simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
        dsimp only [BinFixed.mass, BinFixed.wt, hbn]
        simp [Stage.Obj.Cut.len_bot]
      mesh := fun ε hε => Eventually.of_forall fun _ _ => by dsimp only [hbn]; exact hε.le }
  have hcredit_bound : ∀ s : S.menu, ∀ᶠ n in PackFixed.ultra,
      P.credits (.ordinary s.val) n ≤ -2 := by
    intro s
    let Ps := S.slot s
    let w : ℝ := s.val.width
    have hw_pos : 0 < w := mul_pos s.val.t_pos s.val.toBand.ell_pos
    let A : S.W.Bundle := Ps.can w
    let V1 : Ps.obj.Cut := S.view s X1
    let V1σ : Ps.obj.Cut := Ps.branch σ V1
    have hV1_good : A.Good V1 := slot_good_view_range S s hE11_good.1 hE11_good.2
    have hV1_eq : V1 = (Ps.vert E11).range := view_act_range S s hE11_good.1
    have hV1_len : len V1σ = (w / 2) * len X1 := by
      have h := S.tie.len_branch s σ hFine_X1.good
      rwa [hfinrank2] at h
    have hA_price_le : A.price V1 ≤ S.ordinary s := by
      have h := square_deg_le_ordinary S.toSquare s V1
      rw [hV1_good.price, WithBot.coe_le_coe] at h
      exact h
    have hq_not_dvd2 : ¬ q.val ∣ 2 := fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega
    have hq_not_dvd8 : ¬ q.val ∣ 8 := by
      intro hd
      have h2 : q.val ∣ 2 := q.property.dvd_of_dvd_pow (by simpa using hd : q.val ∣ 2 ^ 3)
      exact hq_not_dvd2 h2
    have hq_not_dvd32 : ¬ q.val ∣ 32 := by
      intro hd
      have h2 : q.val ∣ 2 := q.property.dvd_of_dvd_pow (by simpa using hd : q.val ∣ 2 ^ 5)
      exact hq_not_dvd2 h2
    have hinv8_int := op_integralAt_inv_nat (D := D) (VPlaceRep u2.2) 8 (hu2_fst.symm ▸ hq_not_dvd8)
    have hinv32_int := op_integralAt_inv_nat (D := D) (VPlaceRep u2.2) 32 (hu2_fst.symm ▸ hq_not_dvd32)
    let Fq : Finset (FinPlace D.K) :=
      Finset.univ.map ⟨fun v : VPlace D.K q => (⟨q, v⟩ : FinPlace D.K),
        fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
    have hu2_mem_Fq : u2 ∈ Fq := by
      refine Finset.mem_map.mpr ⟨hu2_fst ▸ u2.2, Finset.mem_univ _, ?_⟩
      cases u2; cases hu2_fst; rfl
    have hdrop : ∀ n : ℕ, 0 ≤ s.val.lo q (n + 1 : ℝ) →
        P.credits (.ordinary s.val) n ≤
          S.ordinary s - (1 / 2) * (s.val.lo q (n + 1 : ℝ) * ((w / 2) * len X1)) := by
      intro n hlo_nn
      let d : ℝ := (n + 1 : ℝ)
      have hd_pos : 0 < d := by positivity
      have hvalid_f : (Fee.ordinary s.val : Fee D).Valid S.menu := ⟨s.2, by simp [Fee.ordinary]⟩
      have hcred_eq : P.credits (.ordinary s.val) n =
          (chargedWithFixed S [mn n] s w).price V1 := by
        have hcr : P.credits (.ordinary s.val) n = (hbn n).credit (.ordinary s.val) := by
          unfold PackFixed.credits
          simp only [P, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
        have hcr_eq' : (hbn n).credit (.ordinary s.val) =
            ((chargedWithFixed S [mn n] s w).price (S.view s X1) - s.val.nu * S.tape.deg [mn n] X1) -
            ((chargedWithFixed S [mn n] s w).price (S.view s ⊥) - s.val.nu * S.tape.deg [mn n] ⊥) := by
          unfold BinFixed.credit phiFixed
          rw [dif_pos hvalid_f, dif_pos hvalid_f]
          rfl
        rw [hcr, hcr_eq']
        rw [show S.view s ⊥ = ⊥ from view_bot_eq S s,
          S.tape.deg_bot, hdeg_zero n, mul_zero, sub_zero, sub_zero]
        have hp_bot : (chargedWithFixed S [mn n] s w).price ⊥ = 0 :=
          WC.Bundle.price_eq _ (WC.Sound.deg_bot _)
        exact sub_eq_self.mpr hp_bot
      have hdeg_eq := WC.Bundle.deg_modify_sum A (basesWithFixed S [mn n] s) (basesWithFixed_fin S [mn n] s)
        Fq (fun u hu => by
          unfold basesWithFixed adjustFixed
          have hne_q : u.1 ≠ (mn n).v.1 := by
            intro heq
            apply hu
            have hq_eq : u.1 = q := heq.trans hu1_fst
            refine Finset.mem_map.mpr ⟨hq_eq ▸ u.2, Finset.mem_univ _, ?_⟩
            cases u; cases hq_eq; rfl
          simp only [List.foldr_cons, List.foldr_nil, hne_q, ite_false]
          rfl) V1
      rw [hV1_good.price, ← WithBot.coe_add] at hdeg_eq
      have hprice_eq : (chargedWithFixed S [mn n] s w).price V1 =
          A.price V1 + ∑ u ∈ Fq, scriptWt D u * (A.red u V1).idx (basesWithFixed S [mn n] s u) (Ps.base u) :=
        WC.Bundle.price_eq _ hdeg_eq
      have hpow_le_base : ∀ u : FinPlace D.K, u.1 = q →
          boardShift Ps.toBoard u d (Ps.base u) ≤ Ps.base u := by
        intro u hu
        unfold boardShift
        split_ifs with hex
        · intro x hx
          have hinv : hex.choose.inv x ∈ Ps.base u := hx
          have hhom : x = Ps.power u d (hex.choose.inv x) := by
            have := hex.choose.right x
            rw [hex.choose_spec.1] at this
            exact this.symm
          rw [hhom]
          have hpos := Ps.pow_pos u hd_pos.le hinv
          exact hpos
        · exact le_rfl
      have hterm_nonpos : ∀ u ∈ Fq,
          scriptWt D u * (A.red u V1).idx (basesWithFixed S [mn n] s u) (Ps.base u) ≤ 0 := by
        intro u _
        apply mul_nonpos_of_nonneg_of_nonpos (VPlaceWeight_pos u.2).le
        have hle_b : basesWithFixed S [mn n] s u ≤ Ps.base u := by
          unfold basesWithFixed adjustFixed
          by_cases hq : u.1 = q
          · simp only [List.foldr_cons, List.foldr_nil, mn, hu1_fst, hq, ite_true]
            intro x hx
            obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
            exact (Ps.base u).add_mem hy.1 (hpow_le_base u hq hz)
          · simp only [List.foldr_cons, List.foldr_nil, mn, hu1_fst, hq, ite_false]
            exact le_rfl
        rw [Tower.Sub.idx_comm (A.red u V1) (basesWithFixed S [mn n] s u) (Ps.base u)]
        exact neg_nonpos.mpr (Tower.Sub.idx_nonneg _ hle_b)
      have hsum_le : ∑ u ∈ Fq,
            scriptWt D u * (A.red u V1).idx (basesWithFixed S [mn n] s u) (Ps.base u) ≤
          scriptWt D u2 * (A.red u2 V1).idx (basesWithFixed S [mn n] s u2) (Ps.base u2) := by
        have hs := Finset.single_le_sum (f := fun u => -(scriptWt D u * (A.red u V1).idx (basesWithFixed S [mn n] s u) (Ps.base u)))
          (fun u hu => neg_nonneg.mpr (hterm_nonpos u hu)) hu2_mem_Fq
        rw [Finset.sum_neg_distrib] at hs
        linarith
      have hshift_lo : boardShift Ps.toBoard u2 d (Ps.base u2) ≤ (Ps.base u2).down (s.val.lo q d) := by
        unfold boardShift
        split_ifs with hex
        · intro x hx
          have hinv : hex.choose.inv x ∈ Ps.base u2 := hx
          have hhom : x = Ps.power u2 d (hex.choose.inv x) := by
            have := hex.choose.right x
            rw [hex.choose_spec.1] at this
            exact this.symm
          have hlo_eq : (Ps.base u2).down (s.val.lo u2.1 d) = (Ps.base u2).down (s.val.lo q d) :=
            congrArg (fun p => (Ps.base u2).down (s.val.lo p d)) hu2_fst
          rw [hhom, ← hlo_eq]
          exact Ps.pow_lo u2 d hinv
        · obtain ⟨F, hF, _⟩ := Ps.calibrated.eq u2
          exact (hex ⟨F.iso d, hF d, hF (-d)⟩).elim
      have henf_eq_base : Ps.enf u2 = Ps.base u2 := by
        refine le_antisymm ?_ (Ps.le_enf u2)
        have hram := Ps.ram u2
        rw [hu2_fst, hram_zero s.val, Tower.Lat.down_zero] at hram
        exact hram
      let R2 : D.R := Op.qpow D.n q (-d) * Bn n
      have hR2_int : Op.IntegralAt (VPlaceRep u2.2) R2 := by
        change Op.IntegralAt (VPlaceRep u2.2) (Op.qpow D.n q (-(n + 1 : ℝ)) * Bn n)
        rw [← hu2_fst]
        exact hBn_div2 n
      have hR2_rat : Op.Rat D.n R2 :=
        op_rat_mul (script_rat_pow D q (-d)) (op_rat_of_good (hBn_good n))
      have hpow_R2 : scriptPow D q d * R2 = Bn n := by
        unfold scriptPow R2
        rw [← mul_assoc, op_qpow_mul_neg', one_mul]
      let Θn : D.Bop := fun br =>
        if br = σ then Op.scalar (std ((8 : D.K)⁻¹)) * (1 - Bn n) * E11 else 0
      let Ωn : D.Bop := fun br =>
        if br = σ then Op.scalar (std ((32 : D.K)⁻¹)) * R2 * (E11 * bOp) else 0
      let Ξn : D.Bop := scriptLift D R2
      have h0_int : Op.IntegralAt (VPlaceRep u2.2) (0 : D.R) := op_integralAt_zero _
      have h0_rat : Op.Rat D.n (0 : D.R) := op_rat_of_good (op_good_zero (Fits.large D.S (n := D.n))).1
      have hB_int : Op.IntegralAt (VPlaceRep u2.2) (Bn n) :=
        op_integralAt_of_integral _ (hBn_good n).integral
      have h1mB_int : Op.IntegralAt (VPlaceRep u2.2) (1 - Bn n) :=
        op_integralAt_sub _ (op_integralAt_one _) hB_int
      have hE11_int : Op.IntegralAt (VPlaceRep u2.2) E11 :=
        op_integralAt_of_integral _ hE11_good.1.integral
      have hb_int : Op.IntegralAt (VPlaceRep u2.2) bOp :=
        op_integralAt_of_integral _ hb_good.1.integral
      have hΘ_rat : scriptBopRat D Θn := fun br => by
        dsimp [Θn]; split_ifs
        · exact op_rat_mul (op_rat_mul hinv8_rat (op_rat_of_good (h1mB_good n))) (op_rat_of_good hE11_good.1)
        · exact h0_rat
      have hΩ_rat : scriptBopRat D Ωn := fun br => by
        dsimp [Ωn]; split_ifs
        · exact op_rat_mul (op_rat_mul hinv32_rat hR2_rat)
            (op_rat_mul (op_rat_of_good hE11_good.1) (op_rat_of_good hb_good.1))
        · exact h0_rat
      have hΞ_rat : scriptBopRat D Ξn := fun _ => hR2_rat
      have hΘ_int : scriptBopIntegralAt D Θn (VPlaceRep u2.2) := fun br => by
        dsimp [Θn]; split_ifs
        · exact op_integralAt_mul _ (op_integralAt_mul _ hinv8_int h1mB_int) hE11_int
        · exact h0_int
      have hΩ_int : scriptBopIntegralAt D Ωn (VPlaceRep u2.2) := fun br => by
        dsimp [Ωn]; split_ifs
        · exact op_integralAt_mul _ (op_integralAt_mul _ hinv32_int hR2_int) (op_integralAt_mul _ hE11_int hb_int)
        · exact h0_int
      have hΞ_int : scriptBopIntegralAt D Ξn (VPlaceRep u2.2) := fun _ => hR2_int
      have hpow_rat : scriptBopRat D (scriptLift D (scriptPow D q d)) := fun _ => script_rat_pow D q d
      let G2 : Ps.obj.Cut := guardFixed S s (mn n) u2
      have hG2_eq : G2 = (Ps.vert (Tn n)).range ⊔ (Ps.pr {1}).range := by
        unfold G2 guardFixed
        rw [view_act_range S s (hTn_good n), hhere_set]
      have hkill_G2 : (Ps.act (Θn - scriptLift D (scriptPow D q d) * Ωn)).map G2 ≤ ⊥ := by
        have hdiff_rat : scriptBopRat D (Θn - scriptLift D (scriptPow D q d) * Ωn) :=
          fun br => op_rat_sub (hΘ_rat br) (op_rat_mul (hpow_rat br) (hΩ_rat br))
        have h1_zero : (Θn - scriptLift D (scriptPow D q d) * Ωn) * scriptProj D {1} = 0 := by
          funext br
          change (Θn br - scriptPow D q d * Ωn br) *
            (if br ∈ ({1} : Set D.Br) then (1 : D.R) else 0) = 0
          by_cases hbr : br = σ
          · rw [hbr, ite_eq_right (by simp [hσne]), mul_zero]
          · have hbr1 : br = 1 := (hbr_all br).resolve_right hbr
            rw [hbr1]
            simp [Θn, Ωn, hσne.symm]
        have hT_zero : (Θn - scriptLift D (scriptPow D q d) * Ωn) * scriptLift D (Tn n) = 0 := by
          funext br
          change (Θn br - scriptPow D q d * Ωn br) * Tn n = 0
          by_cases hbr : br = σ
          · rw [hbr]
            dsimp only [Θn, Ωn, Tn]
            simp only [ite_eq_left rfl]
            have hterm1 : (Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (1 - Bn n) * E11) *
                (Bn n * E11 + (1 - Bn n) * E21) = (1 - Bn n) * Bn n * E11 := by
              rw [mul_add]
              have ht1 : Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (1 - Bn n) * E11 * (Bn n * E11) =
                  (1 - Bn n) * Bn n * E11 := by
                have hcB : Commute (Bn n) E11 := by
                  obtain ⟨z, hz⟩ := hBn_sc n; rw [hz]; exact op_scalar_commute z E11
                calc Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (1 - Bn n) * E11 * (Bn n * E11)
                    = Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (1 - Bn n) * (E11 * Bn n * E11) := by noncomm_ring
                  _ = Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (1 - Bn n) * (Bn n * (E11 * E11)) := by rw [← hcB.eq]; noncomm_ring
                  _ = Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (1 - Bn n) * (Bn n * ((8 : D.R) * E11)) := by rw [hE11_sq]
                  _ = (Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (8 : D.R)) * ((1 - Bn n) * Bn n * E11) := by
                        have h8eq : (8 : D.R) = ((8 : ℕ) : D.R) := by norm_num
                        have c8B : Bn n * (8 : D.R) = (8 : D.R) * Bn n := by
                          rw [h8eq, ← op_scalar_natCast_eq 8]; exact (op_scalar_commute _ _).eq.symm
                        have c8' : (1 - Bn n) * (8 : D.R) = (8 : D.R) * (1 - Bn n) := by
                          rw [h8eq, ← op_scalar_natCast_eq 8]; exact (op_scalar_commute _ _).eq.symm
                        calc Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (1 - Bn n) * (Bn n * ((8 : D.R) * E11))
                            = Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (1 - Bn n) * ((Bn n * (8 : D.R)) * E11) := by noncomm_ring
                          _ = Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (1 - Bn n) * (((8 : D.R) * Bn n) * E11) := by rw [c8B]
                          _ = Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (((1 - Bn n) * (8 : D.R)) * Bn n) * E11 := by noncomm_ring
                          _ = Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (((8 : D.R) * (1 - Bn n)) * Bn n) * E11 := by rw [c8']
                          _ = (Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (8 : D.R)) * ((1 - Bn n) * Bn n * E11) := by noncomm_ring
                  _ = (1 - Bn n) * Bn n * E11 := by rw [hinv8_mul, one_mul]
              have ht2 : Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (1 - Bn n) * E11 * ((1 - Bn n) * E21) = 0 := by
                have hc1B : Commute (1 - Bn n) E11 := by
                  obtain ⟨z, hz⟩ := hBn_sc n
                  rw [hz]; change (1 - Op.scalar z) * E11 = E11 * (1 - Op.scalar z)
                  rw [sub_mul, mul_sub, one_mul, mul_one, (op_scalar_commute z E11).eq]
                calc Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (1 - Bn n) * E11 * ((1 - Bn n) * E21)
                    = Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (1 - Bn n) * ((E11 * (1 - Bn n)) * E21) := by noncomm_ring
                  _ = Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (1 - Bn n) * (((1 - Bn n) * E11) * E21) := by rw [← hc1B.eq]
                  _ = Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (1 - Bn n) * ((1 - Bn n) * (E11 * E21)) := by noncomm_ring
                  _ = 0 := by rw [hE11_E21, mul_zero, mul_zero]
              rw [ht1, ht2, add_zero]
            have hterm2 : (scriptPow D q d * (Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) * R2 * (E11 * bOp))) *
                (Bn n * E11 + (1 - Bn n) * E21) = (1 - Bn n) * Bn n * E11 := by
              have hpre : scriptPow D q d * (Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) * R2 * (E11 * bOp)) =
                  Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) * Bn n * (E11 * bOp) := by
                have cp := (script_scalar_commute (script_scalar_pow D q d) (Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)))).eq
                calc scriptPow D q d * (Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) * R2 * (E11 * bOp))
                    = (scriptPow D q d * Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹))) * (R2 * (E11 * bOp)) := by noncomm_ring
                  _ = (Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) * scriptPow D q d) * (R2 * (E11 * bOp)) := by rw [cp]
                  _ = Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) * (scriptPow D q d * R2) * (E11 * bOp) := by noncomm_ring
                  _ = Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) * Bn n * (E11 * bOp) := by rw [hpow_R2]
              rw [hpre, mul_add]
              have ht1 : Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) * Bn n * (E11 * bOp) * (Bn n * E11) = 0 := by
                have hcB : Commute (Bn n) (E11 * bOp) := by
                  obtain ⟨z, hz⟩ := hBn_sc n; rw [hz]; exact op_scalar_commute z _
                calc Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) * Bn n * (E11 * bOp) * (Bn n * E11)
                    = Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) * Bn n * ((E11 * bOp * Bn n) * E11) := by noncomm_ring
                  _ = Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) * Bn n * ((Bn n * (E11 * bOp)) * E11) := by rw [← hcB.eq]
                  _ = Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) * Bn n * (Bn n * (E11 * bOp * E11)) := by noncomm_ring
                  _ = 0 := by rw [hE11_b_E11, mul_zero, mul_zero]
              have ht2 : Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) * Bn n * (E11 * bOp) * ((1 - Bn n) * E21) =
                  (1 - Bn n) * Bn n * E11 := by
                have hc1B : Commute (1 - Bn n) (E11 * bOp) := by
                  obtain ⟨z, hz⟩ := hBn_sc n
                  rw [hz]; change (1 - Op.scalar z) * _ = _ * (1 - Op.scalar z)
                  rw [sub_mul, mul_sub, one_mul, mul_one, (op_scalar_commute z _).eq]
                have hcB1B : Bn n * (1 - Bn n) = (1 - Bn n) * Bn n := by
                  obtain ⟨z, hz⟩ := hBn_sc n; rw [hz]; noncomm_ring
                have hc32 : Commute (32 : D.R) ((1 - Bn n) * Bn n) := by
                  have h32eq : (32 : D.R) = ((32 : ℕ) : D.R) := by norm_num
                  rw [h32eq, ← op_scalar_natCast_eq 32]; exact op_scalar_commute _ _
                calc Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) * Bn n * (E11 * bOp) * ((1 - Bn n) * E21)
                    = Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) * Bn n * ((E11 * bOp * (1 - Bn n)) * E21) := by noncomm_ring
                  _ = Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) * Bn n * (((1 - Bn n) * (E11 * bOp)) * E21) := by rw [← hc1B.eq]
                  _ = Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) * (Bn n * (1 - Bn n)) * ((E11 * bOp) * E21) := by noncomm_ring
                  _ = Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) * ((1 - Bn n) * Bn n) * ((32 : D.R) * E11) := by rw [hcB1B, hE11b_E21]
                  _ = Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) * (((1 - Bn n) * Bn n) * (32 : D.R)) * E11 := by noncomm_ring
                  _ = Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) * ((32 : D.R) * ((1 - Bn n) * Bn n)) * E11 := by rw [← hc32.eq]
                  _ = (Op.scalar (S := D.S) (G := Gate) (std ((32 : D.K)⁻¹)) * (32 : D.R)) * ((1 - Bn n) * Bn n * E11) := by noncomm_ring
                  _ = (1 - Bn n) * Bn n * E11 := by rw [hinv32_mul, one_mul]
              rw [ht1, ht2, zero_add]
            simp only [ite_true]
            rw [sub_mul, hterm1, hterm2, sub_self]
          · simp [Θn, Ωn, hbr]
        rw [hG2_eq, Stage.Obj.Hom.map_sup]
        refine sup_le ?_ ?_
        · rw [Stage.Obj.Hom.range, ← Stage.Obj.Hom.comp_map,
            show (Ps.act (Θn - scriptLift D (scriptPow D q d) * Ωn)).comp (Ps.vert (Tn n)) =
              Ps.act ((Θn - scriptLift D (scriptPow D q d) * Ωn) * scriptLift D (Tn n)) from
              (Ps.act_mul hdiff_rat (fun _ => op_rat_of_good (hTn_good n))).symm,
            hT_zero, baction_act_zero, Stage.Obj.Hom.zero_map]
        · have hpr_rat : scriptBopRat D (scriptProj D {1}) := fun br => by
            unfold scriptProj; split_ifs
            · exact op_rat_of_good op_good_one_of_fits.1
            · exact h0_rat
          rw [Stage.Obj.Hom.range, ← Stage.Obj.Hom.comp_map,
            show (Ps.act (Θn - scriptLift D (scriptPow D q d) * Ωn)).comp (Ps.pr {1}) =
              Ps.act ((Θn - scriptLift D (scriptPow D q d) * Ωn) * scriptProj D {1}) from
              (Ps.act_mul hdiff_rat hpr_rat).symm,
            h1_zero, baction_act_zero, Stage.Obj.Hom.zero_map]
      have hkill_V1σ : (Ps.act (1 - Θn - scriptLift D (scriptPow D q d) * Ξn)).map V1σ ≤ ⊥ := by
        have hdiff_rat : scriptBopRat D (1 - Θn - scriptLift D (scriptPow D q d) * Ξn) :=
          fun br => op_rat_sub (op_rat_sub (op_rat_of_good op_good_one_of_fits.1) (hΘ_rat br))
            (op_rat_mul (hpow_rat br) (hΞ_rat br))
        have hprσ_rat : scriptBopRat D (scriptProj D {σ}) := fun br => by
          unfold scriptProj; split_ifs
          · exact op_rat_of_good op_good_one_of_fits.1
          · exact h0_rat
        have hE_rat : scriptBopRat D (scriptLift D E11) := fun _ => op_rat_of_good hE11_good.1
        have hzero : (1 - Θn - scriptLift D (scriptPow D q d) * Ξn) *
            (scriptProj D {σ} * scriptLift D E11) = 0 := by
          funext br
          change (1 - Θn br - scriptPow D q d * Ξn br) *
            ((if br ∈ ({σ} : Set D.Br) then (1 : D.R) else 0) * E11) = 0
          by_cases hbr : br = σ
          · rw [hbr]
            dsimp only [Θn, Ξn, scriptLift]
            simp only [Set.mem_singleton_iff, ite_true, ite_eq_left rfl, one_mul]
            rw [hpow_R2]
            have h1 : (1 - Bn n) * E11 = Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (1 - Bn n) * (E11 * E11) := by
              rw [hE11_sq]
              have c8 : Commute (8 : D.R) (1 - Bn n) := by
                have h8eq : (8 : D.R) = ((8 : ℕ) : D.R) := by norm_num
                rw [h8eq, ← op_scalar_natCast_eq 8]; exact op_scalar_commute _ _
              calc (1 - Bn n) * E11
                  = (Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (8 : D.R)) * ((1 - Bn n) * E11) := by
                      rw [hinv8_mul, one_mul]
                _ = Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (((8 : D.R) * (1 - Bn n)) * E11) := by noncomm_ring
                _ = Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (((1 - Bn n) * (8 : D.R)) * E11) := by rw [← c8.eq]
                _ = Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (1 - Bn n) * ((8 : D.R) * E11) := by noncomm_ring
            calc (1 - Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (1 - Bn n) * E11 - Bn n) * E11
                = (1 - Bn n) * E11 - Op.scalar (S := D.S) (G := Gate) (std ((8 : D.K)⁻¹)) * (1 - Bn n) * (E11 * E11) := by noncomm_ring
              _ = 0 := by rw [← h1, sub_self]
          · rw [ite_eq_right (by simp [hbr]), zero_mul, mul_zero]
        have hV1σ_eq : V1σ = (Ps.act (scriptProj D {σ} * scriptLift D E11)).range := by
          change (Ps.pr {σ}).map V1 = _
          rw [hV1_eq, Stage.Obj.Hom.range, Stage.Obj.Hom.range, ← Stage.Obj.Hom.comp_map,
            Ps.act_mul hprσ_rat hE_rat]
        rw [hV1σ_eq, Stage.Obj.Hom.range, ← Stage.Obj.Hom.comp_map,
          show (Ps.act (1 - Θn - scriptLift D (scriptPow D q d) * Ξn)).comp
              (Ps.act (scriptProj D {σ} * scriptLift D E11)) =
            Ps.act ((1 - Θn - scriptLift D (scriptPow D q d) * Ξn) *
              (scriptProj D {σ} * scriptLift D E11)) from
            (Ps.act_mul hdiff_rat (fun br => op_rat_mul (hprσ_rat br) (hE_rat br))).symm,
          hzero, baction_act_zero, Stage.Obj.Hom.zero_map]
      have hred_le_down : ∀ x : Ps.loc u2,
          x ∈ basesWithFixed S [mn n] s u2 → x ∈ A.red u2 V1σ →
          x ∈ (Ps.base u2).down (s.val.lo q d) := by
        intro x hxb hxr
        have hbf : basesWithFixed S [mn n] s u2 =
            subPart (Ps.red u2 G2) (Ps.base u2) (boardShift Ps.toBoard u2 d (Ps.base u2)) := by
          unfold basesWithFixed adjustFixed
          simp only [List.foldr_cons, List.foldr_nil, mn, hu1_fst, hu2_fst, ite_true, ite_eq_left rfl, G2]
          rfl
        rw [hbf] at hxb
        obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hxb
        have hz_lo : z ∈ (Ps.base u2).down (s.val.lo q d) := hshift_lo hz
        have hz_base : z ∈ Ps.base u2 := (Ps.base u2).down_le hlo_nn hz_lo
        have hy_base : y ∈ Ps.base u2 := hy.1
        have hpow_eq : Ps.hot u2 (scriptLift D (scriptPow D q d)) = Ps.power u2 d :=
          congrArg (fun p => Ps.hot u2 (scriptLift D (scriptPow D p d))) hu2_fst.symm
        have hpow_sends : ∀ t : Ps.loc u2, t ∈ Ps.base u2 →
            Ps.power u2 d t ∈ (Ps.base u2).down (s.val.lo q d) := by
          intro t ht
          have hlo_eq : (Ps.base u2).down (s.val.lo u2.1 d) = (Ps.base u2).down (s.val.lo q d) :=
            congrArg (fun p => (Ps.base u2).down (s.val.lo p d)) hu2_fst
          rw [← hlo_eq]
          exact Ps.pow_lo u2 d ht
        have hΘ_sends : (Ps.hot u2 Θn).Sends (Ps.base u2) (Ps.base u2) := by
          have hs := (S.full s).enf_maps hΘ_rat u2 hΘ_int
          rwa [henf_eq_base] at hs
        have hΩ_sends : (Ps.hot u2 Ωn).Sends (Ps.base u2) (Ps.base u2) := by
          have hs := (S.full s).enf_maps hΩ_rat u2 hΩ_int
          rwa [henf_eq_base] at hs
        have hΞ_sends : (Ps.hot u2 Ξn).Sends (Ps.base u2) (Ps.base u2) := by
          have hs := (S.full s).enf_maps hΞ_rat u2 hΞ_int
          rwa [henf_eq_base] at hs
        have h1_rat : scriptBopRat D (1 : D.Bop) := fun _ => op_rat_of_good op_good_one_of_fits.1
        have hΩp_rat : scriptBopRat D (scriptLift D (scriptPow D q d) * Ωn) :=
          fun br => op_rat_mul (hpow_rat br) (hΩ_rat br)
        have hΘp_rat : scriptBopRat D (1 - Θn) :=
          fun br => op_rat_sub (h1_rat br) (hΘ_rat br)
        have hΞp_rat : scriptBopRat D (scriptLift D (scriptPow D q d) * Ξn) :=
          fun br => op_rat_mul (hpow_rat br) (hΞ_rat br)
        have hhy0 : Ps.hot u2 (Θn - scriptLift D (scriptPow D q d) * Ωn) y = 0 :=
          hot_eq_zero_of_map_bot Ps.toBoard u2
            (fun br => op_rat_sub (hΘ_rat br) (hΩp_rat br))
            hkill_G2 hy.2
        rw [hot_sub Ps.toBoard u2 hΘ_rat hΩp_rat,
          hot_mul Ps.toBoard u2 hpow_rat hΩ_rat,
          hpow_eq,
          Tower.Hom.sub_apply, Tower.Hom.comp_apply] at hhy0
        have hΘy : Ps.hot u2 Θn y ∈ (Ps.base u2).down (s.val.lo q d) := by
          rw [sub_eq_zero.mp hhy0]
          exact hpow_sends _ (hΩ_sends hy_base)
        have hΘz : Ps.hot u2 Θn z ∈ (Ps.base u2).down (s.val.lo q d) :=
          hΘ_sends.down (s.val.lo q d) hz_lo
        have hΘyz : Ps.hot u2 Θn (y + z) ∈ (Ps.base u2).down (s.val.lo q d) := by
          rw [map_add]
          exact ((Ps.base u2).down (s.val.lo q d)).add_mem hΘy hΘz
        have hxr0 : Ps.hot u2 (1 - Θn - scriptLift D (scriptPow D q d) * Ξn) (y + z) = 0 :=
          hot_eq_zero_of_map_bot Ps.toBoard u2
            (fun br => op_rat_sub (hΘp_rat br) (hΞp_rat br))
            hkill_V1σ hxr
        rw [hot_sub Ps.toBoard u2 hΘp_rat hΞp_rat,
          hot_sub Ps.toBoard u2 h1_rat hΘ_rat,
          hot_one, hot_mul Ps.toBoard u2 hpow_rat hΞ_rat,
          hpow_eq,
          Tower.Hom.sub_apply, Tower.Hom.sub_apply, Tower.Hom.comp_apply] at hxr0
        have hΞyz : Ps.power u2 d (Ps.hot u2 Ξn (y + z)) ∈ (Ps.base u2).down (s.val.lo q d) :=
          hpow_sends _ (hΞ_sends ((Ps.base u2).add_mem hy_base hz_base))
        have hyz_eq : y + z = Ps.hot u2 Θn (y + z) + Ps.power u2 d (Ps.hot u2 Ξn (y + z)) := by
          have hsub := sub_eq_zero.mp hxr0
          rw [← hsub, add_sub_cancel]
          rfl
        rw [hyz_eq]
        exact ((Ps.base u2).down (s.val.lo q d)).add_mem hΘyz hΞyz
      have hidx_lb : s.val.lo q d * ((w / 2) * len X1) ≤
          (A.red u2 V1).idx (Ps.base u2) (basesWithFixed S [mn n] s u2) := by
        let L := basesWithFixed S [mn n] s u2
        let B0 := Ps.base u2
        let D0 := B0.down (s.val.lo q d)
        have hL_le_B0 : L ≤ B0 := by
          have hbf : L = subPart (Ps.red u2 G2) B0 (boardShift Ps.toBoard u2 d B0) := by
            unfold L basesWithFixed adjustFixed
            simp only [List.foldr_cons, List.foldr_nil, mn, hu1_fst, hu2_fst, ite_true, ite_eq_left rfl, G2]
            rfl
          rw [hbf]
          intro x hx
          obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
          exact B0.add_mem hy.1 (hpow_le_base u2 hu2_fst hz)
        have hidx_sub : (A.red u2 V1σ).idx B0 L ≤ (A.red u2 V1).idx B0 L :=
          Tower.Sub.idx_mono (by
            have hsp : V1σ ≤ V1 := S.tie.split s hFine_X1.good σ
            exact A.red_mono u2 hsp) hL_le_B0
        have hidx_D0 : (A.red u2 V1σ).idx B0 D0 = (A.red u2 V1σ).rank * s.val.lo q d :=
          Tower.Sub.idx_down _ B0 _
        have hrank_V1σ : (A.red u2 V1σ).rank = (w / 2) * len X1 := by
          rw [show (A.red u2 V1σ).rank = len V1σ from WC.Sound.rank_red A u2 V1σ, hV1_len]
        have hLD0_eq : (A.red u2 V1σ).subLat L ≤ (A.red u2 V1σ).subLat D0 := by
          intro x hx
          exact hred_le_down x.val hx x.property
        have hidx_LD0 : (A.red u2 V1σ).idx B0 D0 ≤ (A.red u2 V1σ).idx B0 L := by
          rw [← Tower.Sub.idx_subLat (A.red u2 V1σ) B0 D0,
            ← Tower.Sub.idx_subLat (A.red u2 V1σ) B0 L,
            Tower.Lat.idx_eq, Tower.Lat.idx_eq]
          exact sub_le_sub_left (len_mono hLD0_eq) _
        rw [hidx_D0, hrank_V1σ, mul_comm] at hidx_LD0
        exact hidx_LD0.trans hidx_sub
      rw [hcred_eq]
      have hwt : scriptWt D u2 = 1 / 2 := by
        change VPlaceWeight u2.2 = 1 / 2
        cases u2; cases hu2_fst; exact hw2
      have hsum_final :
          (chargedWithFixed S [mn n] s w).price V1 ≤
            S.ordinary s + scriptWt D u2 * (A.red u2 V1).idx (basesWithFixed S [mn n] s u2) (Ps.base u2) := by
        linarith
      rw [hwt, show (A.red u2 V1).idx (basesWithFixed S [mn n] s u2) (Ps.base u2) =
        -((A.red u2 V1).idx (Ps.base u2) (basesWithFixed S [mn n] s u2)) from
          Tower.Sub.idx_comm (A.red u2 V1) _ _] at hsum_final
      linarith
    have hc_pos : 0 < (1 / 2 : ℝ) * ((w / 2) * len X1) :=
      mul_pos (by norm_num) (mul_pos (div_pos hw_pos (by norm_num)) hlen_X1_pos)
    have hb_pos : 0 < s.val.b := s.val.toBand.pos'
    obtain ⟨N0, hN0⟩ := exists_nat_gt
      ((max 0 (s.val.err q) + (max 0 (S.ordinary s) + 2) / ((1 / 2) * ((w / 2) * len X1))) * s.val.b)
    have hge_N0 : ∀ᶠ n : ℕ in PackFixed.ultra, N0 ≤ n :=
      Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop N0)
    filter_upwards [hge_N0] with n hn
    have hd_ge : (N0 : ℝ) ≤ (n + 1 : ℝ) := by
      have : N0 ≤ n + 1 := by omega
      exact_mod_cast this
    have hd_nn : (0 : ℝ) ≤ (n + 1 : ℝ) :=
      (Nat.cast_nonneg n).trans (le_add_of_nonneg_right zero_le_one)
    have hlo_eq : s.val.lo q (n + 1 : ℝ) = (n + 1 : ℝ) / s.val.b - s.val.err q := by
      unfold Stamp.lo
      rw [min_eq_right (div_le_div_of_nonneg_left hd_nn s.val.pos s.val.lt.le)]
    have hlo_ge : (max 0 (S.ordinary s) + 2) / ((1 / 2) * ((w / 2) * len X1)) ≤ s.val.lo q (n + 1 : ℝ) := by
      rw [hlo_eq, le_sub_iff_add_le]
      have h1 : max 0 (s.val.err q) + (max 0 (S.ordinary s) + 2) / ((1 / 2) * ((w / 2) * len X1)) ≤
          (n + 1 : ℝ) / s.val.b :=
        (le_div_iff₀ hb_pos).mpr (le_trans (le_of_lt hN0) hd_ge)
      calc (max 0 (S.ordinary s) + 2) / ((1 / 2) * ((w / 2) * len X1)) + s.val.err q
          ≤ (max 0 (S.ordinary s) + 2) / ((1 / 2) * ((w / 2) * len X1)) + max 0 (s.val.err q) := add_le_add_right (le_max_right 0 (s.val.err q)) _
        _ = max 0 (s.val.err q) + (max 0 (S.ordinary s) + 2) / ((1 / 2) * ((w / 2) * len X1)) := add_comm _ _
        _ ≤ (n + 1 : ℝ) / s.val.b := h1
    have hlo_nn : 0 ≤ s.val.lo q (n + 1 : ℝ) :=
      le_trans (div_nonneg (add_nonneg (le_max_left 0 _) (by norm_num)) hc_pos.le) hlo_ge
    have hmul : max 0 (S.ordinary s) + 2 ≤
        (1 / 2) * (s.val.lo q (n + 1 : ℝ) * ((w / 2) * len X1)) := by
      have hm := (div_le_iff₀ hc_pos).mp hlo_ge
      rwa [mul_left_comm] at hm
    calc P.credits (.ordinary s.val) n
        ≤ S.ordinary s - (1 / 2) * (s.val.lo q (n + 1 : ℝ) * ((w / 2) * len X1)) := hdrop n hlo_nn
      _ ≤ max 0 (S.ordinary s) - (max 0 (S.ordinary s) + 2) :=
          sub_le_sub (le_max_right 0 (S.ordinary s)) hmul
      _ = -2 := by rw [sub_add_eq_sub_sub, sub_self, zero_sub]
  have hFits : P.Fits ⊤ :=
    { sub := fun _ => hS_menu.ge
      bound := fun s => ⟨-2, hcredit_bound ⟨s.val, hS_menu.symm ▸ s.property⟩⟩ }
  obtain ⟨S', _, ⟨tr⟩⟩ := RebuildTheoryFixed.rebuild P hFits
  let s0 : S'.menu := S'.long 0
  let f0 : Fee D := Fee.ordinary s0.val
  have hf0 : f0.Valid S'.menu := ⟨s0.2, by simp [f0, Fee.ordinary]⟩
  have htr_ev := tr.fee hf0 1 zero_lt_one
  have hcr_ev := hcredit_bound ⟨s0.val, hS_menu.symm ▸ trivial⟩
  have : Filter.NeBot (PackFixed.ultra) := by infer_instance
  obtain ⟨n, h1, h2⟩ := (htr_ev.and hcr_ev).exists
  have hnn : 0 ≤ len X1 * S'.fee f0 :=
    mul_nonneg hlen_X1_pos.le (fee_nonneg_fixed S'.toSquare f0)
  linarith

end Conjectures.Bsd.ShaOpsP643RebuildTheory
