/-
Copyright (c) 2026 Xinghan Project Contributors.
Released under the MIT License (see repository root LICENSE).

Standalone pure-Mathlib (Lean 4.36.0) formalization for the Xinghan Project (星汉计划)
`观测与四色` & `算术与观测` research lines (`0 sorry`, standard axioms
`[propext, Classical.choice, Quot.sound]`):

1. `TreeStructureAndBinaryParity`:
   - `two_pow_add_inj`: Unconditional two-term binary power sum injectivity
     (`a ≤ b → a' ≤ b' → 2^a + 2^b = 2^a' + 2^b' → a = a' ∧ b = b'`) without sum hypotheses.
   - `tree_diam_le_internalCount_add_one`: Geodesic interior bound `G.diam ≤ internalCount G + 1`.
   - `rootedProduct_internalCount_le_branchCount`: In any non-trivial uniform rooted product
     `G ⊙_{r₀} B`, every internal vertex of `G` lifts to a branching vertex (`3 ≤ degree`),
     driving all-order rooted-product closure for bounded-branching trees.
2. `SprayMomentAndListBridge`:
   - Centered spanning-subforest moment operator `mom`, `center`, `coil`, `probe`, `plainShape`
     over `Polynomial R` for arbitrary commutative rings `R`.
   - Ring-homomorphism base-change functoriality (`push_mom`, `push_center`, `push_coil`,
     `push_probe`) and exact zeroth-order arm/gap cancellation (`probe_zero_eq_plainShape`).
   - Exact isomorphism `listMom_listProbe_eq_mom_probe` between `Polynomial R` evaluation and
     computable coefficient lists, plus the 6 canonical 6-hub skeletons `Topology6` / `Six`.
3. `GleamOverlayCancellation`:
   - First-variation `Cell` / `Overlay` / `Parallel` / `Matched` symmetry-cancellation calculus
     (`Matched.zero`) cancelling zeroth-order background terms to isolate linear flux residuals.
4. `Jet4HankelHierarchy`:
   - Truncated 1-Jet (`Jet1 R`) and 4-Jet (`Jet4 R = R[ε]/(ε⁵)`) commutative ring instances.
   - `4 × 4` Hankel moment matrix `hankelMatrix4 μ`, closed-form determinant
     `hankelMatrix4_det_eq_hankel4`, exact 4-point Vandermonde square factorization
     `hankelMatrix4_four_point_vandermonde`, **Rank-≤ 3 Palette Blindness Theorem**
     (`hankelMatrix4_three_point_zero`), and **4-Point Strict Positivity** (`hankel4_four_point_pos`).
   - **Complete Higher-Order Symmetry-Cancellation Hierarchy**:
     * `syzygyTotalPath6_19_t0_cancel_and_t1_sep` (`n = 19` intra-`path6` barrier resolved at `[t¹]`),
     * `syzygyCrossSkeleton24_t0_cancel_and_t1_sep` (`n = 24` cross-skeleton `longFork` vs `symFork`
       barrier resolved at `[t¹]`),
     * `syzygyUltimatePath6_24_t0_cancel_and_t1_sep` (`n = 24` simultaneous 3-channel `Spin × Percolation × Grid`
       annihilation pair resolved at `[t¹]`),
     * `syzygyHankelPath6_24_t0_t3_cancel_and_t4_hankel_det` (`n = 24` fourth-order pair where
       `[t⁰] = [t¹] = [t²] = [t³] = 0` identically for ALL moment sequences `μ`, and `[t⁴]`
       cancels cleanly to `-3 * (hankelMatrix4 μ).det`, vanishing on all `≤ 3`-point palettes
       and evaluating to `-6912 ≠ 0` on the balanced 4-point rational palette).
-/
import Mathlib

noncomputable section

namespace Xinghan.ChromaticTreesHigherOrderHankel

open Finset SimpleGraph Polynomial Matrix

/-! ## 1. Binary-Power Bipartition Injectivity & Rooted-Product Branching Lift -/

/-- Unconditional two-term binary power sum injectivity without prior sum equality. -/
theorem two_pow_add_inj {a b a' b' : ℕ}
    (hab : a ≤ b) (hab' : a' ≤ b')
    (hpow : (2 : ℕ) ^ a + 2 ^ b = 2 ^ a' + 2 ^ b') :
    a = a' ∧ b = b' := by
  have no_lt : ∀ {x y x' y' : ℕ}, x ≤ y → x' ≤ y' → x < x' →
      (2 : ℕ) ^ x + 2 ^ y ≠ 2 ^ x' + 2 ^ y' := by
    intro x y x' y' hxy hx'y' hlt heq
    have hfacL : 2 ^ x * (1 + 2 ^ (y - x)) = 2 ^ x + 2 ^ y := by
      rw [Nat.mul_add, mul_one, ← pow_add, Nat.add_sub_of_le hxy]
    have hfacR : 2 ^ x * (2 ^ (x' - x) + 2 ^ (y' - x)) = 2 ^ x' + 2 ^ y' := by
      rw [Nat.mul_add, ← pow_add, ← pow_add,
        Nat.add_sub_of_le (le_of_lt hlt),
        Nat.add_sub_of_le (le_trans (le_of_lt hlt) hx'y')]
    have hdiv : 1 + 2 ^ (y - x) = 2 ^ (x' - x) + 2 ^ (y' - x) :=
      Nat.mul_left_cancel (Nat.two_pow_pos x) (hfacL.trans (heq.trans hfacR.symm))
    have hx'1 : x' - x = (x' - x - 1) + 1 := by omega
    have hy'1 : y' - x = (y' - x - 1) + 1 := by omega
    rw [hx'1, hy'1, pow_succ, pow_succ] at hdiv
    have hp1 : 1 ≤ 2 ^ (x' - x - 1) := Nat.two_pow_pos _
    have hp2 : 1 ≤ 2 ^ (y' - x - 1) := Nat.two_pow_pos _
    rcases eq_or_lt_of_le hxy with rfl | hxy_lt
    · simp only [Nat.sub_self, pow_zero] at hdiv
      omega
    · have hyx1 : y - x = (y - x - 1) + 1 := by omega
      rw [hyx1, pow_succ] at hdiv
      omega
  rcases lt_trichotomy a a' with hlt | rfl | hgt
  · exact (no_lt hab hab' hlt hpow).elim
  · exact ⟨rfl, Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.add_left_cancel hpow)⟩
  · exact (no_lt hab' hab hgt hpow.symm).elim

/-- Count of internal vertices (`2 ≤ degree`) of a finite simple graph on `Fin r`. -/
def internalCount {r : ℕ} (G : SimpleGraph (Fin r)) : ℕ := by
  classical
  exact (Finset.univ.filter fun u : Fin r => 2 ≤ G.degree u).card

/-- Count of branching vertices (`3 ≤ degree`) of a finite simple graph on `Fin n`. -/
def branchCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun u : Fin n => 3 ≤ G.degree u).card

/-- Uniform rooted product `G ⊙_{r₀} B` gluing a copy of `(B, r₀)` at every vertex of `G`. -/
def uniformRootedProduct {r q : ℕ} (G : SimpleGraph (Fin r)) (B : SimpleGraph (Fin q))
    (r0 : Fin q) : SimpleGraph (Fin r × Fin q) :=
  SimpleGraph.fromRel fun a b =>
    (a.1 = b.1 ∧ B.Adj a.2 b.2) ∨ (G.Adj a.1 b.1 ∧ a.2 = r0 ∧ b.2 = r0)

private lemma deg_ge_two_of_two_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u₁ u₂ : V}
    (h1 : G.Adj v u₁) (h2 : G.Adj v u₂) (h12 : u₁ ≠ u₂) :
    2 ≤ G.degree v := by
  have hsub : ({u₁, u₂} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_neighborFinset]
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_pair h12, card_neighborFinset_eq_degree] at hc

private lemma deg_ge_three_of_three_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u₁ u₂ u₃ : V}
    (h1 : G.Adj v u₁) (h2 : G.Adj v u₂) (h3 : G.Adj v u₃)
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃) :
    3 ≤ G.degree v := by
  have hsub : ({u₁, u₂, u₃} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_neighborFinset]
    rcases hx with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
  have hc := Finset.card_le_card hsub
  have hnot : u₁ ∉ ({u₂, u₃} : Finset V) := by simp [h12, h13]
  rw [Finset.card_insert_of_notMem hnot, Finset.card_pair h23,
    card_neighborFinset_eq_degree] at hc
  exact hc

/-- Every finite tree satisfies `G.diam ≤ internalCount G + 1`. -/
theorem tree_diam_le_internalCount_add_one {r : ℕ} {G : SimpleGraph (Fin r)}
    (hG : G.IsTree) :
    G.diam ≤ internalCount G + 1 := by
  classical
  by_cases hd1 : G.diam ≤ 1
  · omega
  have : Nonempty (Fin r) := hG.connected.nonempty
  obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hlen⟩ := hG.connected.exists_walk_length_eq_dist a b
  have hdist_vert (k : ℕ) (hk : k ≤ p.length) : G.dist a (p.getVert k) = k := by
    have h1 : G.dist a (p.getVert k) ≤ k := by
      have hh := SimpleGraph.dist_le (p.take k)
      rw [p.take_length, Nat.min_eq_left hk] at hh
      exact hh
    have h2 : G.dist (p.getVert k) b ≤ p.length - k := by
      have hh := SimpleGraph.dist_le (p.drop k)
      rw [p.drop_length] at hh
      exact hh
    have htri := hG.connected.dist_triangle (u := a) (v := p.getVert k) (w := b)
    omega
  let f : Fin (p.length - 1) → Fin r := fun i => p.getVert (i.1 + 1)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have di := hdist_vert (i.1 + 1) (by omega)
    have dj := hdist_vert (j.1 + 1) (by omega)
    dsimp [f] at hij
    rw [hij] at di
    exact Fin.ext (by omega)
  have hf_mem (i : Fin (p.length - 1)) :
      f i ∈ Finset.univ.filter (fun u : Fin r => 2 ≤ G.degree u) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    let m := i.1 + 1
    have hadj_prev : G.Adj (p.getVert m) (p.getVert (m - 1)) := by
      have h := p.adj_getVert_succ (i := m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega] at h
      exact h.symm
    have hadj_next : G.Adj (p.getVert m) (p.getVert (m + 1)) :=
      p.adj_getVert_succ (i := m) (by omega)
    have hne : p.getVert (m - 1) ≠ p.getVert (m + 1) := by
      intro heq
      have d1 := hdist_vert (m - 1) (by omega)
      have d2 := hdist_vert (m + 1) (by omega)
      rw [heq] at d1; omega
    exact deg_ge_two_of_two_adj hadj_prev hadj_next hne
  have hsub : Finset.univ.map ⟨f, hf_inj⟩ ⊆
      Finset.univ.filter (fun u : Fin r => 2 ≤ G.degree u) := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hu
    exact hf_mem i
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_fin] at hcard
  unfold internalCount
  omega

/-- Every internal vertex of `G` lifts to a branching vertex in `T ≃g uniformRootedProduct G B r0`. -/
theorem rootedProduct_internalCount_le_branchCount {n r q : ℕ}
    {T : SimpleGraph (Fin n)} {G : SimpleGraph (Fin r)} {B : SimpleGraph (Fin q)} {r0 : Fin q}
    (hq : 2 ≤ q) (hB : B.IsTree) (e : T ≃g uniformRootedProduct G B r0) :
    internalCount G ≤ branchCount T := by
  classical
  have hy_ex : ∃ y : Fin q, r0 ≠ y := by
    by_cases h0 : r0.1 = 0
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have hv := congrArg Fin.val h; dsimp at hv; omega
    · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
      have hv := congrArg Fin.val h; dsimp at hv; omega
  have hwalk_step : ∀ {x y : Fin q}, x ≠ y → B.Walk x y → ∃ b : Fin q, B.Adj x b := by
    intro x y hne w
    cases w with
    | nil => exact (hne rfl).elim
    | cons hadj _ => exact ⟨_, hadj⟩
  obtain ⟨y, hy_ne⟩ := hy_ex
  obtain ⟨w⟩ := hB.connected r0 y
  obtain ⟨b, hb⟩ := hwalk_step hy_ne w
  have hb_ne : b ≠ r0 := fun h => B.ne_of_adj hb h.symm
  let g : Fin r → Fin n := fun u => e.symm (u, r0)
  have hg_inj : Function.Injective g := fun _ _ heq => congrArg Prod.fst (e.symm.injective heq)
  have hsub : (Finset.univ.filter fun u : Fin r => 2 ≤ G.degree u).map ⟨g, hg_inj⟩ ⊆
      Finset.univ.filter fun x : Fin n => 3 ≤ T.degree x := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    have hu2 : 2 ≤ G.degree u := (Finset.mem_filter.mp hu).2
    rw [← card_neighborFinset_eq_degree] at hu2
    obtain ⟨v₁, hv₁, v₂, hv₂, hv12⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset u).card)
    rw [mem_neighborFinset] at hv₁ hv₂
    have hadj1 : (uniformRootedProduct G B r0).Adj (u, r0) (v₁, r0) := by
      simp [uniformRootedProduct, SimpleGraph.fromRel_adj, hv₁, G.ne_of_adj hv₁]
    have hadj2 : (uniformRootedProduct G B r0).Adj (u, r0) (v₂, r0) := by
      simp [uniformRootedProduct, SimpleGraph.fromRel_adj, hv₂, G.ne_of_adj hv₂]
    have hadj3 : (uniformRootedProduct G B r0).Adj (u, r0) (u, b) := by
      simp [uniformRootedProduct, SimpleGraph.fromRel_adj, hb, hb_ne.symm]
    have hRP3 : 3 ≤ (uniformRootedProduct G B r0).degree (u, r0) :=
      deg_ge_three_of_three_adj hadj1 hadj2 hadj3
        (fun h => hv12 (congrArg Prod.fst h))
        (fun h => hb_ne (congrArg Prod.snd h).symm)
        (fun h => hb_ne (congrArg Prod.snd h).symm)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp [g]
    rwa [e.symm.degree_eq]
  have hcard := Finset.card_le_card hsub
  unfold internalCount branchCount
  simpa using hcard

/-! ## 2. Centered Spanning-Subforest `Spray` Operator, Zeroth-Order Cancellation & List Bridge -/

/-- Linear moment evaluation functional `∑ aᵢ Xⁱ ↦ ∑ aᵢ μ(i)` on `R[X]`. -/
def mom {R : Type*} [CommRing R] (μ : ℕ → R) : R[X] →ₗ[R] R where
  toFun p := p.sum fun i a => a * μ i
  map_add' p q := by
    rw [Polynomial.sum_add_index] <;> simp [add_mul]
  map_smul' c p := by
    rw [Polynomial.sum_smul_index]
    · simp only [Polynomial.sum, Finset.mul_sum, smul_eq_mul, RingHom.id_apply, mul_assoc]
    · intro i; simp

@[simp] lemma mom_zero {R : Type*} [CommRing R] (μ : ℕ → R) : mom μ 0 = 0 := map_zero _

lemma mom_add {R : Type*} [CommRing R] (μ : ℕ → R) (p q : R[X]) :
    mom μ (p + q) = mom μ p + mom μ q := map_add _ p q

lemma mom_sub {R : Type*} [CommRing R] (μ : ℕ → R) (p q : R[X]) :
    mom μ (p - q) = mom μ p - mom μ q := map_sub _ p q

@[simp] lemma mom_C_mul_X_pow {R : Type*} [CommRing R] (μ : ℕ → R) (a : R) (k : ℕ) :
    mom μ (C a * X ^ k) = a * μ k := by
  rw [C_mul_X_pow_eq_monomial]
  change (monomial k a).sum (fun i c => c * μ i) = a * μ k
  rw [Polynomial.sum_monomial_index]
  simp

@[simp] lemma mom_C {R : Type*} [CommRing R] (μ : ℕ → R) (a : R) :
    mom μ (C a) = a * μ 0 := by
  simpa using mom_C_mul_X_pow μ a 0

@[simp] lemma mom_one {R : Type*} [CommRing R] (μ : ℕ → R) :
    mom μ 1 = μ 0 := by
  simpa using mom_C μ (1 : R)

@[simp] lemma mom_X_pow {R : Type*} [CommRing R] (μ : ℕ → R) (k : ℕ) :
    mom μ (X ^ k) = μ k := by
  simpa using mom_C_mul_X_pow μ (1 : R) k

@[simp] lemma mom_X {R : Type*} [CommRing R] (μ : ℕ → R) :
    mom μ X = μ 1 := by
  simpa using mom_X_pow μ 1

lemma mom_C_mul {R : Type*} [CommRing R] (μ : ℕ → R) (c : R) (p : R[X]) :
    mom μ (C c * p) = c * mom μ p := by
  rw [← smul_eq_C_mul]
  exact (mom μ).map_smul c p

/-- Centering projection `p ↦ p - C(mom μ p)` representing keep-minus-cut across a tree edge. -/
def center {R : Type*} [CommRing R] (μ : ℕ → R) (p : R[X]) : R[X] :=
  p - C (mom μ p)

lemma center_idem {R : Type*} [CommRing R] {μ : ℕ → R} (h0 : μ 0 = 1) (p : R[X]) :
    center μ (center μ p) = center μ p := by
  simp [center, mom_sub, mom_C, h0]

/-- Infinitesimal/finite vertex mark polynomial `V(t) = 1 + t X`. -/
def V {R : Type*} [CommRing R] (t : R) : R[X] := 1 + C t * X

/-- Iterated path-subdivision transfer operator along `k` degree-2 internal vertices. -/
def coil {R : Type*} [CommRing R] (μ : ℕ → R) (t : R) (s : R[X]) : ℕ → R[X]
  | 0 => s
  | k + 1 => center μ (V t * coil μ t s k)

/-- Compressed hub-spider tree shape built from pendant path fans and subdivided hub links. -/
inductive Shape where
  | fan (L : List ℕ)
  | link (a b : Shape) (k : ℕ)
  deriving DecidableEq, Repr

/-- Arbitrary-order `Spray` probe polynomial `probe μ t a ∈ R[X]`. -/
def probe {R : Type*} [CommRing R] (μ : ℕ → R) (t : R) : Shape → R[X]
  | .fan L => V t * (L.map fun i => coil μ t X (i - 1)).prod
  | .link a b k => probe μ t a * coil μ t (center μ (probe μ t b)) k

/-- Zeroth-order (`t = 0`) Steiner skeleton polynomial `plainShape μ a ∈ R[X]`. -/
def plainShape {R : Type*} [CommRing R] (μ : ℕ → R) : Shape → R[X]
  | .fan L => X ^ L.length
  | .link a b _ => plainShape μ a * center μ (plainShape μ b)

lemma push_mom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (μ : ℕ → R) (p : R[X]) :
    φ (mom μ p) = mom (φ ∘ μ) (p.map φ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [mom_add, map_add, hp, hq, Polynomial.map_add, mom_add]
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial, mom_C_mul_X_pow, map_mul, Polynomial.map_mul,
      map_C, Polynomial.map_pow, map_X, mom_C_mul_X_pow, Function.comp_apply]

lemma push_center {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (μ : ℕ → R) (p : R[X]) :
    (center μ p).map φ = center (φ ∘ μ) (p.map φ) := by
  rw [center, Polynomial.map_sub, map_C, push_mom, center]

lemma push_coil {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (μ : ℕ → R) (t : R) (s : R[X]) (k : ℕ) :
    (coil μ t s k).map φ = coil (φ ∘ μ) (φ t) (s.map φ) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [coil, push_center, V, ih]

lemma push_probe {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (μ : ℕ → R) (t : R) (a : Shape) :
    (probe μ t a).map φ = probe (φ ∘ μ) (φ t) a := by
  induction a with
  | fan L =>
    simp only [probe, Polynomial.map_mul, V, Polynomial.map_add, Polynomial.map_one,
      map_C, map_X]
    congr 1
    induction L with
    | nil => simp
    | cons i L ih =>
      simp [List.prod_cons, Polynomial.map_mul, push_coil, ih]
  | link a b k iha ihb =>
    simp [probe, iha, ihb, push_coil, push_center]

lemma coil_zero_center {R : Type*} [CommRing R] {μ : ℕ → R} (h0 : μ 0 = 1)
    (p : R[X]) (k : ℕ) :
    coil μ 0 (center μ p) k = center μ p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [coil, V, ih, center_idem h0]

lemma coil_zero_X {R : Type*} [CommRing R] {μ : ℕ → R} (h0 : μ 0 = 1) (h1 : μ 1 = 0)
    (k : ℕ) :
    coil μ 0 X k = X := by
  have hX : center μ (X : R[X]) = X := by simp [center, h1]
  rw [← hX]
  simpa [hX] using coil_zero_center h0 (X : R[X]) k

/-- **Zeroth-Order Gap & Arm Cancellation Theorem**:
At `t = 0`, `probe μ 0 a` cancels all pendant arm lengths and all internal hub-to-hub gaps
identically, reducing to the pure hub-cardinality Steiner polynomial `plainShape μ a`. -/
theorem probe_zero_eq_plainShape {R : Type*} [CommRing R] {μ : ℕ → R}
    (h0 : μ 0 = 1) (h1 : μ 1 = 0) (a : Shape) :
    probe μ 0 a = plainShape μ a := by
  induction a with
  | fan L =>
    simp only [probe, plainShape, V, map_zero, zero_mul, add_zero, one_mul]
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.map_cons, List.prod_cons, coil_zero_X h0 h1, ih, List.length_cons, pow_succ']
  | link a b k iha ihb =>
    rw [probe, plainShape, iha, ihb, coil_zero_center h0]

/-- Computable coefficient-list mirror of `R[X]` for fast kernel/ring evaluation. -/
def ofListAux {R : Type*} [CommRing R] : ℕ → List R → R[X]
  | _, [] => 0
  | k, a :: as => C a * X ^ k + ofListAux (k + 1) as

def ofList {R : Type*} [CommRing R] (as : List R) : R[X] := ofListAux 0 as

def listMomAux {R : Type*} [CommRing R] (μ : ℕ → R) : ℕ → List R → R
  | _, [] => 0
  | k, a :: as => a * μ k + listMomAux μ (k + 1) as

def listMom {R : Type*} [CommRing R] (μ : ℕ → R) (as : List R) : R := listMomAux μ 0 as

def listAdd {R : Type*} [CommRing R] : List R → List R → List R
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: listAdd as bs

def listScale {R : Type*} [CommRing R] (c : R) : List R → List R
  | [] => []
  | b :: bs => (c * b) :: listScale c bs

def listMul {R : Type*} [CommRing R] : List R → List R → List R
  | [], _ => []
  | a :: as, bs => listAdd (listScale a bs) (0 :: listMul as bs)

def listCenter {R : Type*} [CommRing R] (μ : ℕ → R) : List R → List R
  | [] => []
  | a :: as => (a - listMom μ (a :: as)) :: as

def listV {R : Type*} [CommRing R] (t : R) : List R := [1, t]
def listX {R : Type*} [CommRing R] : List R := [0, 1]

def listCoil {R : Type*} [CommRing R] (μ : ℕ → R) (t : R) (s : List R) : ℕ → List R
  | 0 => s
  | k + 1 => listCenter μ (listMul (listV t) (listCoil μ t s k))

def listProbe {R : Type*} [CommRing R] (μ : ℕ → R) (t : R) : Shape → List R
  | .fan L => L.foldl (fun acc i => listMul acc (listCoil μ t listX (i - 1))) (listV t)
  | .link a b k => listMul (listProbe μ t a) (listCoil μ t (listCenter μ (listProbe μ t b)) k)

lemma listProbe_link {R : Type*} [CommRing R] (μ : ℕ → R) (t : R) (a b : Shape) (k : ℕ) :
    listProbe μ t (.link a b k) =
      listMul (listProbe μ t a) (listCoil μ t (listCenter μ (listProbe μ t b)) k) := rfl

private lemma mom_ofListAux {R : Type*} [CommRing R] (μ : ℕ → R) :
    ∀ (k : ℕ) (as : List R), mom μ (ofListAux k as) = listMomAux μ k as
  | _, [] => by simp [ofListAux, listMomAux]
  | k, a :: as => by
    rw [ofListAux, listMomAux, mom_add, mom_C_mul_X_pow, mom_ofListAux μ (k + 1) as]

lemma mom_ofList {R : Type*} [CommRing R] (μ : ℕ → R) (as : List R) :
    mom μ (ofList as) = listMom μ as :=
  mom_ofListAux μ 0 as

private lemma ofListAux_add {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (as bs : List R), ofListAux k (listAdd as bs) = ofListAux k as + ofListAux k bs
  | _, [], bs => by simp [listAdd, ofListAux]
  | _, a :: as, [] => by simp [listAdd, ofListAux]
  | k, a :: as, b :: bs => by
    simp only [listAdd, ofListAux, map_add, add_mul, ofListAux_add (k + 1) as bs]
    ring

private lemma ofListAux_scale {R : Type*} [CommRing R] (c : R) :
    ∀ (k : ℕ) (bs : List R), ofListAux k (listScale c bs) = C c * ofListAux k bs
  | _, [] => by simp [listScale, ofListAux]
  | k, b :: bs => by
    rw [listScale, ofListAux, ofListAux, map_mul, ofListAux_scale c (k + 1) bs]
    ring

private lemma X_mul_ofListAux {R : Type*} [CommRing R] :
    ∀ (k : ℕ) (as : List R), X * ofListAux k as = ofListAux (k + 1) as
  | _, [] => by simp [ofListAux]
  | k, a :: as => by
    rw [ofListAux, ofListAux, mul_add, ← X_mul_ofListAux (k + 1) as, pow_succ]
    ring

private lemma ofListAux_mul {R : Type*} [CommRing R] :
    ∀ (as : List R) (k : ℕ) (bs : List R),
      ofListAux k (listMul as bs) = ofListAux k as * ofListAux 0 bs
  | [], _, _ => by simp [listMul, ofListAux]
  | a :: as, k, bs => by
    rw [listMul, ofListAux_add, ofListAux_scale, ofListAux, map_zero, zero_mul, zero_add,
      ofListAux_mul as (k + 1) bs, ofListAux, add_mul]
    have hshift : ofListAux (k + 1) as = X * ofListAux k as := (X_mul_ofListAux k as).symm
    have hpow : C a * X ^ k * ofListAux 0 bs = C a * ofListAux k bs := by
      clear ofListAux_mul hshift
      induction bs generalizing k with
      | nil => simp [ofListAux]
      | cons b bs ih =>
        have ih' : C a * X ^ k * (X * ofListAux 0 bs) = C a * (X * ofListAux k bs) := by
          calc C a * X ^ k * (X * ofListAux 0 bs)
            _ = X * (C a * X ^ k * ofListAux 0 bs) := by ring
            _ = X * (C a * ofListAux k bs) := by rw [ih k]
            _ = C a * (X * ofListAux k bs) := by ring
        rw [ofListAux, ofListAux, ← X_mul_ofListAux 0 bs, ← X_mul_ofListAux k bs, pow_zero]
        linear_combination ih'
    rw [hshift, ← hpow]

lemma ofList_mul {R : Type*} [CommRing R] (as bs : List R) :
    ofList (listMul as bs) = ofList as * ofList bs :=
  ofListAux_mul as 0 bs

lemma ofList_center {R : Type*} [CommRing R] (μ : ℕ → R) (as : List R) :
    ofList (listCenter μ as) = center μ (ofList as) := by
  cases as with
  | nil => simp [listCenter, ofList, ofListAux, center]
  | cons a as =>
    rw [listCenter, center, mom_ofList, ofList, ofListAux, ofList, ofListAux, pow_zero,
      mul_one, mul_one, map_sub]
    ring

lemma ofList_V {R : Type*} [CommRing R] (t : R) : ofList (listV t) = V t := by
  simp [listV, ofList, ofListAux, V]

lemma ofList_X {R : Type*} [CommRing R] : ofList (listX : List R) = X := by
  simp [listX, ofList, ofListAux]

lemma ofList_coil {R : Type*} [CommRing R] (μ : ℕ → R) (t : R) (s : List R) (k : ℕ) :
    ofList (listCoil μ t s k) = coil μ t (ofList s) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [listCoil, ofList_center, ofList_mul, ofList_V, ih, coil]

private lemma ofList_foldl_fan {R : Type*} [CommRing R] (μ : ℕ → R) (t : R) :
    ∀ (L : List ℕ) (acc : List R),
      ofList (L.foldl (fun cur i => listMul cur (listCoil μ t listX (i - 1))) acc) =
        ofList acc * (L.map fun i => coil μ t X (i - 1)).prod
  | [], acc => by simp
  | i :: L, acc => by
    rw [List.foldl_cons, ofList_foldl_fan μ t L, ofList_mul, ofList_coil, ofList_X,
      List.map_cons, List.prod_cons, mul_assoc]

lemma ofList_listProbe {R : Type*} [CommRing R] (μ : ℕ → R) (t : R) (a : Shape) :
    ofList (listProbe μ t a) = probe μ t a := by
  induction a with
  | fan L =>
    rw [listProbe, ofList_foldl_fan, ofList_V, probe]
  | link a b k iha ihb =>
    rw [listProbe, ofList_mul, iha, ofList_coil, ofList_center, ihb, probe]

/-- Exact bridge theorem equating `listMom μ (listProbe μ t a)` with `mom μ (probe μ t a)`. -/
theorem listMom_listProbe_eq_mom_probe {R : Type*} [CommRing R]
    (μ : ℕ → R) (t : R) (a : Shape) :
    listMom μ (listProbe μ t a) = mom μ (probe μ t a) := by
  rw [← ofList_listProbe, mom_ofList]

/-- The six canonical unlabeled 6-vertex hub topologies (`OEIS A000055(6) = 6`). -/
inductive Topology6 where
  | path6
  | longFork
  | doubleFork
  | symFork
  | fourFork
  | fiveStar
  deriving DecidableEq, Repr

/-- Canonical 6-hub tree blueprint around hub-centroid `C`. -/
structure Six where
  kind : Topology6
  A : List ℕ
  B : List ℕ
  C : List ℕ
  D : List ℕ
  E : List ℕ
  F : List ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ
  m : ℕ
  deriving DecidableEq, Repr

def Six.tree (d : Six) : Shape :=
  let a := Shape.fan d.A
  let b := Shape.fan d.B
  let c := Shape.fan d.C
  let q := Shape.fan d.D
  let e := Shape.fan d.E
  let r := Shape.fan d.F
  match d.kind with
  | .path6 => (c.link (b.link (a.link r d.i) d.j) d.k).link (q.link e d.m) d.l
  | .longFork => ((c.link (b.link (a.link r d.i) d.j) d.k).link q d.l).link e d.m
  | .doubleFork => ((c.link ((b.link a d.i).link r d.j) d.k).link q d.l).link e d.m
  | .symFork => ((c.link (b.link a d.i) d.j).link (q.link r d.k) d.l).link e d.m
  | .fourFork => (((c.link (b.link a d.i) d.j).link r d.k).link q d.l).link e d.m
  | .fiveStar => ((((c.link a d.i).link b d.j).link r d.k).link q d.l).link e d.m

/-! ## 3. Truncated 1-Jet (`Jet1 R`) and 4-Jet (`Jet4 R = R[ε]/(ε⁵)`) Rings & `Overlay` Cancellation -/

/-- Truncated 1-jet ring `R[ε]/(ε²)` with explicit fields `(c0, c1)`. -/
@[ext]
structure Jet1 (R : Type*) where
  c0 : R
  c1 : R
  deriving DecidableEq, Repr

namespace Jet1

section Ring
variable {R : Type*} [CommRing R]

def const (a : R) : Jet1 R := ⟨a, 0⟩
def eps : Jet1 R := ⟨0, 1⟩

instance : Zero (Jet1 R) := ⟨⟨0, 0⟩⟩
instance : One (Jet1 R) := ⟨⟨1, 0⟩⟩
instance : Add (Jet1 R) := ⟨fun u v => ⟨u.c0 + v.c0, u.c1 + v.c1⟩⟩
instance : Neg (Jet1 R) := ⟨fun u => ⟨-u.c0, -u.c1⟩⟩
instance : Sub (Jet1 R) := ⟨fun u v => ⟨u.c0 - v.c0, u.c1 - v.c1⟩⟩
instance : Mul (Jet1 R) := ⟨fun u v => ⟨u.c0 * v.c0, u.c0 * v.c1 + u.c1 * v.c0⟩⟩
instance : NatCast (Jet1 R) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (Jet1 R) := ⟨fun n => ⟨n, 0⟩⟩

@[simp] lemma zero_c0 : (0 : Jet1 R).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : Jet1 R).c1 = 0 := rfl
@[simp] lemma one_c0 : (1 : Jet1 R).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : Jet1 R).c1 = 0 := rfl
@[simp] lemma add_c0 (u v : Jet1 R) : (u + v).c0 = u.c0 + v.c0 := rfl
@[simp] lemma add_c1 (u v : Jet1 R) : (u + v).c1 = u.c1 + v.c1 := rfl
@[simp] lemma neg_c0 (u : Jet1 R) : (-u).c0 = -u.c0 := rfl
@[simp] lemma neg_c1 (u : Jet1 R) : (-u).c1 = -u.c1 := rfl
@[simp] lemma sub_c0 (u v : Jet1 R) : (u - v).c0 = u.c0 - v.c0 := rfl
@[simp] lemma sub_c1 (u v : Jet1 R) : (u - v).c1 = u.c1 - v.c1 := rfl
@[simp] lemma mul_c0 (u v : Jet1 R) : (u * v).c0 = u.c0 * v.c0 := rfl
@[simp] lemma mul_c1 (u v : Jet1 R) : (u * v).c1 = u.c0 * v.c1 + u.c1 * v.c0 := rfl
@[simp] lemma natCast_c0 (n : ℕ) : (n : Jet1 R).c0 = n := rfl
@[simp] lemma natCast_c1 (n : ℕ) : (n : Jet1 R).c1 = 0 := rfl
@[simp] lemma intCast_c0 (n : ℤ) : (n : Jet1 R).c0 = n := rfl
@[simp] lemma intCast_c1 (n : ℤ) : (n : Jet1 R).c1 = 0 := rfl

instance : CommRing (Jet1 R) where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  natCast := Nat.cast
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  npow := npowRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  intCast := Int.cast
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

end Ring
end Jet1

/-- Signed mass-pattern `Cell` for `Gleam` `Overlay` first-variation symmetry cancellation. -/
structure Cell where
  m : ℕ
  a : ℤ
  j : ℤ

def Cell.mix (u v : Cell) : Cell := ⟨u.m + v.m, u.a + v.a, u.j + v.j⟩
def cellSeed (k : ℤ) : Cell := ⟨0, 0, k⟩

def cellJet {R : Type*} [CommRing R] (μ : ℕ → R) (u : Cell) : Jet1 R :=
  ⟨μ u.m, (u.j : R) * μ (u.m + 1) - (u.a : R) * μ 2 * μ (u.m - 1)⟩

structure Parallel1 {R : Type*} [CommRing R] (u v d : Jet1 R) : Prop where
  left : u.c0 = d.c0
  right : v.c0 = d.c0
  delta : u.c1 - v.c1 = d.c1

structure Overlay (u v d : Cell) : Prop where
  left : u.m = d.m
  right : v.m = d.m
  arm : u.a - v.a = d.a
  inc : u.j - v.j = d.j

inductive Form where
  | tip (u : Cell)
  | join (a b : Form) (k : ℤ)

def Form.run {R : Type*} [CommRing R] (μ : ℕ → R) :
    Form → (Cell → Jet1 R) → Cell → Jet1 R
  | .tip v, f, u => f (u.mix v)
  | .join a b k, f, u =>
      a.run μ (b.run μ f) (u.mix (cellSeed k)) -
        a.run μ f (u.mix (cellSeed k)) * b.run μ (cellJet μ) (cellSeed k)

def Form.read {R : Type*} [CommRing R] (μ : ℕ → R) (a : Form) : Jet1 R :=
  a.run μ (cellJet μ) (cellSeed 0)

inductive Matched : Form → Form → Form → Prop where
  | tip {u v d : Cell} (h : Overlay u v d) : Matched (.tip u) (.tip v) (.tip d)
  | join {a b c x y z : Form} {k l m : ℤ}
      (p : Matched a b c) (q : Matched x y z) (e : k - l = m) :
      Matched (.join a x k) (.join b y l) (.join c z m)

lemma Parallel1.sub {R : Type*} [CommRing R] {u v d x y z : Jet1 R}
    (a : Parallel1 u v d) (b : Parallel1 x y z) :
    Parallel1 (u - x) (v - y) (d - z) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Jet1.sub_c0, Jet1.sub_c1, a.left, b.left, a.right, b.right, ← a.delta, ← b.delta]
  ring

lemma Parallel1.mul {R : Type*} [CommRing R] {u v d x y z : Jet1 R}
    (a : Parallel1 u v d) (b : Parallel1 x y z) :
    Parallel1 (u * x) (v * y) (d * z) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Jet1.mul_c0, Jet1.mul_c1, a.left, b.left, a.right, b.right, ← a.delta, ← b.delta]
  ring

lemma Overlay.mix {u v d x y z : Cell} (a : Overlay u v d) (b : Overlay x y z) :
    Overlay (u.mix x) (v.mix y) (d.mix z) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Cell.mix, a.left, b.left, a.right, b.right, ← a.arm, ← b.arm, ← a.inc, ← b.inc] <;>
    ring

lemma Overlay.eval {R : Type*} [CommRing R] {u v d : Cell} (h : Overlay u v d) (μ : ℕ → R) :
    Parallel1 (cellJet μ u) (cellJet μ v) (cellJet μ d) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [cellJet, h.left, h.right, ← h.arm, ← h.inc, Int.cast_sub]
  ring

/-- **`Overlay` First-Variation Symmetry-Cancellation Theorem (`Matched.zero`)**:
Whenever two `Form` trees `a, b` have matched mass patterns (`Matched a b c`) and identical
`read μ` evaluation, all zeroth-order background terms cancel to force `(c.read μ).c1 = 0`. -/
theorem Matched.zero {R : Type*} [CommRing R] {a b c : Form} (e : Matched a b c)
    {μ : ℕ → R} (p : a.read μ = b.read μ) : (c.read μ).c1 = 0 := by
  have hrun : ∀ {x y z : Form}, Matched x y z →
      ∀ {f g h : Cell → Jet1 R},
        (∀ {u v d : Cell}, Overlay u v d → Parallel1 (f u) (g v) (h d)) →
        ∀ {u v d : Cell}, Overlay u v d →
          Parallel1 (x.run μ f u) (y.run μ g v) (z.run μ h d) := by
    intro x y z hm
    induction hm with
    | tip ht =>
      intro f g h hf u v d ho
      exact hf (ho.mix ht)
    | @join _ _ _ _ _ _ k l m _ _ hk iha ihb =>
      intro f g h hf u v d ho
      have hs : Overlay (cellSeed k) (cellSeed l) (cellSeed m) := ⟨rfl, rfl, sub_zero (0 : ℤ), hk⟩
      exact (iha (ihb hf) (ho.mix hs)).sub
        ((iha hf (ho.mix hs)).mul (ihb (fun t => t.eval μ) hs))
  have hpar : Parallel1 (a.read μ) (b.read μ) (c.read μ) :=
    hrun e (fun t => t.eval μ) ⟨rfl, rfl, sub_zero (0 : ℤ), sub_zero (0 : ℤ)⟩
  rw [← hpar.delta, p, sub_self]

/-- Truncated 4-jet ring `R[ε]/(ε⁵)` for fourth-order `Spray` & Hankel cancellation. -/
@[ext]
structure Jet4 (R : Type*) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R
  deriving DecidableEq, Repr

namespace Jet4

section Ring
variable {R : Type*} [CommRing R]

def const (a : R) : Jet4 R := ⟨a, 0, 0, 0, 0⟩
def eps : Jet4 R := ⟨0, 1, 0, 0, 0⟩

instance : Zero (Jet4 R) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : One (Jet4 R) := ⟨⟨1, 0, 0, 0, 0⟩⟩
instance : Add (Jet4 R) := ⟨fun u v => ⟨u.c0 + v.c0, u.c1 + v.c1, u.c2 + v.c2, u.c3 + v.c3, u.c4 + v.c4⟩⟩
instance : Neg (Jet4 R) := ⟨fun u => ⟨-u.c0, -u.c1, -u.c2, -u.c3, -u.c4⟩⟩
instance : Sub (Jet4 R) := ⟨fun u v => ⟨u.c0 - v.c0, u.c1 - v.c1, u.c2 - v.c2, u.c3 - v.c3, u.c4 - v.c4⟩⟩
instance : Mul (Jet4 R) := ⟨fun u v =>
  ⟨u.c0 * v.c0,
   u.c0 * v.c1 + u.c1 * v.c0,
   u.c0 * v.c2 + u.c1 * v.c1 + u.c2 * v.c0,
   u.c0 * v.c3 + u.c1 * v.c2 + u.c2 * v.c1 + u.c3 * v.c0,
   u.c0 * v.c4 + u.c1 * v.c3 + u.c2 * v.c2 + u.c3 * v.c1 + u.c4 * v.c0⟩⟩
instance : NatCast (Jet4 R) := ⟨fun n => ⟨n, 0, 0, 0, 0⟩⟩
instance : IntCast (Jet4 R) := ⟨fun n => ⟨n, 0, 0, 0, 0⟩⟩

@[simp] lemma zero_c0 : (0 : Jet4 R).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : Jet4 R).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : Jet4 R).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : Jet4 R).c3 = 0 := rfl
@[simp] lemma zero_c4 : (0 : Jet4 R).c4 = 0 := rfl
@[simp] lemma one_c0 : (1 : Jet4 R).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : Jet4 R).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : Jet4 R).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : Jet4 R).c3 = 0 := rfl
@[simp] lemma one_c4 : (1 : Jet4 R).c4 = 0 := rfl
@[simp] lemma add_c0 (u v : Jet4 R) : (u + v).c0 = u.c0 + v.c0 := rfl
@[simp] lemma add_c1 (u v : Jet4 R) : (u + v).c1 = u.c1 + v.c1 := rfl
@[simp] lemma add_c2 (u v : Jet4 R) : (u + v).c2 = u.c2 + v.c2 := rfl
@[simp] lemma add_c3 (u v : Jet4 R) : (u + v).c3 = u.c3 + v.c3 := rfl
@[simp] lemma add_c4 (u v : Jet4 R) : (u + v).c4 = u.c4 + v.c4 := rfl
@[simp] lemma neg_c0 (u : Jet4 R) : (-u).c0 = -u.c0 := rfl
@[simp] lemma neg_c1 (u : Jet4 R) : (-u).c1 = -u.c1 := rfl
@[simp] lemma neg_c2 (u : Jet4 R) : (-u).c2 = -u.c2 := rfl
@[simp] lemma neg_c3 (u : Jet4 R) : (-u).c3 = -u.c3 := rfl
@[simp] lemma neg_c4 (u : Jet4 R) : (-u).c4 = -u.c4 := rfl
@[simp] lemma sub_c0 (u v : Jet4 R) : (u - v).c0 = u.c0 - v.c0 := rfl
@[simp] lemma sub_c1 (u v : Jet4 R) : (u - v).c1 = u.c1 - v.c1 := rfl
@[simp] lemma sub_c2 (u v : Jet4 R) : (u - v).c2 = u.c2 - v.c2 := rfl
@[simp] lemma sub_c3 (u v : Jet4 R) : (u - v).c3 = u.c3 - v.c3 := rfl
@[simp] lemma sub_c4 (u v : Jet4 R) : (u - v).c4 = u.c4 - v.c4 := rfl
@[simp] lemma mul_c0 (u v : Jet4 R) : (u * v).c0 = u.c0 * v.c0 := rfl
@[simp] lemma mul_c1 (u v : Jet4 R) : (u * v).c1 = u.c0 * v.c1 + u.c1 * v.c0 := rfl
@[simp] lemma mul_c2 (u v : Jet4 R) : (u * v).c2 = u.c0 * v.c2 + u.c1 * v.c1 + u.c2 * v.c0 := rfl
@[simp] lemma mul_c3 (u v : Jet4 R) :
    (u * v).c3 = u.c0 * v.c3 + u.c1 * v.c2 + u.c2 * v.c1 + u.c3 * v.c0 := rfl
@[simp] lemma mul_c4 (u v : Jet4 R) :
    (u * v).c4 = u.c0 * v.c4 + u.c1 * v.c3 + u.c2 * v.c2 + u.c3 * v.c1 + u.c4 * v.c0 := rfl
@[simp] lemma natCast_c0 (n : ℕ) : (n : Jet4 R).c0 = n := rfl
@[simp] lemma natCast_c1 (n : ℕ) : (n : Jet4 R).c1 = 0 := rfl
@[simp] lemma natCast_c2 (n : ℕ) : (n : Jet4 R).c2 = 0 := rfl
@[simp] lemma natCast_c3 (n : ℕ) : (n : Jet4 R).c3 = 0 := rfl
@[simp] lemma natCast_c4 (n : ℕ) : (n : Jet4 R).c4 = 0 := rfl
@[simp] lemma intCast_c0 (n : ℤ) : (n : Jet4 R).c0 = n := rfl
@[simp] lemma intCast_c1 (n : ℤ) : (n : Jet4 R).c1 = 0 := rfl
@[simp] lemma intCast_c2 (n : ℤ) : (n : Jet4 R).c2 = 0 := rfl
@[simp] lemma intCast_c3 (n : ℤ) : (n : Jet4 R).c3 = 0 := rfl
@[simp] lemma intCast_c4 (n : ℤ) : (n : Jet4 R).c4 = 0 := rfl

instance : CommRing (Jet4 R) where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  natCast := Nat.cast
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  npow := npowRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  intCast := Int.cast
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

end Ring
end Jet4

/-! ## 4. `4 × 4` Hankel Moment Matrix, Vandermonde Square Identity & Rank-≤ 3 Palette Blindness -/

/-- The `4 × 4` Hankel moment matrix `H_{i, j} = μ(i + j)` (`0 ≤ i, j ≤ 3`). -/
def hankelMatrix4 {R : Type*} (μ : ℕ → R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j => μ (i.1 + j.1)

/-- Closed-form polynomial of `det(hankelMatrix4 μ)` for centered moments (`μ 0 = 1, μ 1 = 0`). -/
def hankel4 {R : Type*} [CommRing R] (μ : ℕ → R) : R :=
  -(μ 2 ^ 3 * μ 6) + 2 * (μ 2 ^ 2 * μ 3 * μ 5) + μ 2 ^ 2 * μ 4 ^ 2 -
    3 * (μ 2 * μ 3 ^ 2 * μ 4) + μ 2 * μ 4 * μ 6 - μ 2 * μ 5 ^ 2 +
    μ 3 ^ 4 - μ 3 ^ 2 * μ 6 + 2 * (μ 3 * μ 4 * μ 5) - μ 4 ^ 3

/-- Explicit `4 × 4` determinant expansion via `det_succ_row_zero` and `det_fin_three`. -/
private lemma det_fin_four {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  dsimp [Fin.succAbove]
  ring

/-- Exact equality between `(hankelMatrix4 μ).det` and `hankel4 μ` when `μ 0 = 1, μ 1 = 0`. -/
theorem hankelMatrix4_det_eq_hankel4 {R : Type*} [CommRing R] {μ : ℕ → R}
    (h0 : μ 0 = 1) (h1 : μ 1 = 0) :
    (hankelMatrix4 μ).det = hankel4 μ := by
  rw [det_fin_four]
  dsimp [hankelMatrix4]
  rw [h0, h1]
  unfold hankel4
  ring

/-- **4-Point Weighted Vandermonde Square Factorization of `det(hankelMatrix4 μ)`**:
For any 4-point moment sequence `μ k = ∑_{a=1..4} wₐ xₐᵏ` over any commutative ring `R`,
the `4 × 4` Hankel determinant factors identically as `w₁ w₂ w₃ w₄ ∏_{a < b} (x_b - x_a)²`. -/
theorem hankelMatrix4_four_point_vandermonde {R : Type*} [CommRing R]
    (w₁ w₂ w₃ w₄ x₁ x₂ x₃ x₄ : R) :
    (hankelMatrix4 (fun k => w₁ * x₁ ^ k + w₂ * x₂ ^ k + w₃ * x₃ ^ k + w₄ * x₄ ^ k)).det =
      w₁ * w₂ * w₃ * w₄ *
        ((x₂ - x₁) ^ 2 * (x₃ - x₁) ^ 2 * (x₄ - x₁) ^ 2 *
         (x₃ - x₂) ^ 2 * (x₄ - x₂) ^ 2 * (x₄ - x₃) ^ 2) := by
  rw [det_fin_four]
  dsimp [hankelMatrix4]
  ring

/-- **Rank-≤ 3 Palette Blindness Theorem**:
Any moment sequence supported on at most 3 palette weights (`μ k = w₁ x₁ᵏ + w₂ x₂ᵏ + w₃ x₃ᵏ`)
annihilates the `4 × 4` Hankel determinant identically over every commutative ring `R`. -/
theorem hankelMatrix4_three_point_zero {R : Type*} [CommRing R]
    (w₁ w₂ w₃ x₁ x₂ x₃ : R) :
    (hankelMatrix4 (fun k => w₁ * x₁ ^ k + w₂ * x₂ ^ k + w₃ * x₃ ^ k)).det = 0 := by
  have h := hankelMatrix4_four_point_vandermonde w₁ w₂ w₃ 0 x₁ x₂ x₃ 0
  simpa using h

/-- **4-Point Palette Strict Positivity Theorem**:
For any 4 strictly ordered rational nodes `x₁ < x₂ < x₃ < x₄` and positive weights `w₁..w₄ > 0`,
the `4 × 4` Hankel determinant is strictly positive (`0 < det`). -/
theorem hankelMatrix4_four_point_pos {w₁ w₂ w₃ w₄ x₁ x₂ x₃ x₄ : ℚ}
    (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hw₃ : 0 < w₃) (hw₄ : 0 < w₄)
    (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄) :
    0 < (hankelMatrix4 (fun k => w₁ * x₁ ^ k + w₂ * x₂ ^ k + w₃ * x₃ ^ k + w₄ * x₄ ^ k)).det := by
  rw [hankelMatrix4_four_point_vandermonde]
  have h13 : x₁ < x₃ := h12.trans h23
  have h14 : x₁ < x₄ := h13.trans h34
  have h24 : x₂ < x₄ := h23.trans h34
  have p12 : 0 < (x₂ - x₁) ^ 2 := sq_pos_of_pos (sub_pos.mpr h12)
  have p13 : 0 < (x₃ - x₁) ^ 2 := sq_pos_of_pos (sub_pos.mpr h13)
  have p14 : 0 < (x₄ - x₁) ^ 2 := sq_pos_of_pos (sub_pos.mpr h14)
  have p23 : 0 < (x₃ - x₂) ^ 2 := sq_pos_of_pos (sub_pos.mpr h23)
  have p24 : 0 < (x₄ - x₂) ^ 2 := sq_pos_of_pos (sub_pos.mpr h24)
  have p34 : 0 < (x₄ - x₃) ^ 2 := sq_pos_of_pos (sub_pos.mpr h34)
  positivity

/-! ## 5. Higher-Order Symmetry-Cancellation Hierarchy Across `n = 19` and `n = 24` Syzygies -/

section SyzygyHierarchy
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000

/-- Order-19 intra-`path6` syzygy pair (`Spin × Percolation` barrier). -/
def syzygyTotalPath6A_19 : Six :=
  ⟨.path6, [1], [1], [1], [2], [1, 3], [1, 2], 0, 1, 0, 0, 0⟩

def syzygyTotalPath6B_19 : Six :=
  ⟨.path6, [1], [1], [2], [1], [1, 2], [1, 3], 0, 1, 0, 0, 0⟩

private lemma eval_syzygyTotalPath6A_19 {R : Type*} [CommRing R] {μ : ℕ → R}
    (h0 : μ 0 = 1) (h1 : μ 1 = 0) :
    listMom (Jet1.const ∘ μ) (listProbe (Jet1.const ∘ μ) Jet1.eps syzygyTotalPath6A_19.tree) =
      (Jet1.mk ((3 : R) * (μ 2 * μ 3 ^ 2) + (-2 : R) * (μ 2 * μ 6) + (3 : R) * (μ 2 ^ 2 * μ 4) + -(μ 2 ^ 4) + (-2 : R) * (μ 3 * μ 5) + -(μ 4 ^ 2) + μ 8) ((54 : R) * (μ 2 * μ 3 * μ 4) + (-21 : R) * (μ 2 * μ 7) + (29 : R) * (μ 2 ^ 2 * μ 5) + (-34 : R) * (μ 2 ^ 3 * μ 3) + (-19 : R) * (μ 3 * μ 6) + (8 : R) * (μ 3 ^ 3) + (-20 : R) * (μ 4 * μ 5) + (11 : R) * (μ 9)) : Jet1 R) := by
  have hf1 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [1]) = [
      Jet1.mk (0) (0),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((1 : R))
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hf2 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [1, 2]) = [
      Jet1.mk (0) (0),
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc3 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 2)) ((-2 : R) * (μ 3)),
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl4 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan [1]) (Shape.fan [1, 2]) 0) = [
      Jet1.mk (0) (0),
      Jet1.mk (-(μ 2)) ((-2 : R) * (μ 3)),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf1, hf2, hc3]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc5 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (-(μ 2)) ((-2 : R) * (μ 3)),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 3)) ((2 : R) * (μ 2 ^ 2) + (-3 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-2 : R) * (μ 3)),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hq6 : listCenter (Jet1.const ∘ μ) (listMul (listV Jet1.eps) [
      Jet1.mk (-(μ 3)) ((2 : R) * (μ 2 ^ 2) + (-3 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-2 : R) * (μ 3)),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ]) = [
      Jet1.mk (-(μ 3)) ((3 : R) * (μ 2 ^ 2) + (-4 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-3 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((4 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listMul, listAdd, listScale, listV, listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl7 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [1]) (Shape.fan [1, 2]) 0) 1) = [
      Jet1.mk (0) (0),
      Jet1.mk (-(μ 3)) ((3 : R) * (μ 2 ^ 2) + (-4 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-4 : R) * (μ 3)),
      Jet1.mk (0) ((-4 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((5 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf1, hl4, hc5]
    dsimp only [listCoil]
    rw [hq6]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc8 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (-(μ 3)) ((3 : R) * (μ 2 ^ 2) + (-4 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-4 : R) * (μ 3)),
      Jet1.mk (0) ((-4 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((5 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (μ 2 ^ 2 + -(μ 4)) ((8 : R) * (μ 2 * μ 3) + (-5 : R) * (μ 5)),
      Jet1.mk (-(μ 3)) ((3 : R) * (μ 2 ^ 2) + (-4 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-4 : R) * (μ 3)),
      Jet1.mk (0) ((-4 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((5 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl9 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [1]) (Shape.fan [1, 2]) 0) 1) 0) = [
      Jet1.mk (0) (0),
      Jet1.mk (μ 2 ^ 2 + -(μ 4)) ((8 : R) * (μ 2 * μ 3) + (-5 : R) * (μ 5)),
      Jet1.mk (-(μ 3)) ((4 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-5 : R) * (μ 3)),
      Jet1.mk (0) ((-5 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((6 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf1, hl7, hc8]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hf10 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [2]) = [
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hf11 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [1, 3]) = [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc12 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl13 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan [2]) (Shape.fan [1, 3]) 0) = [
      Jet1.mk (0) (μ 2 ^ 2),
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-5 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((5 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf10, hf11, hc12]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc14 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (μ 2 ^ 2),
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-5 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((5 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 3)) ((5 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-5 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((5 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl15 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [1]) (Shape.fan [1, 2]) 0) 1) 0) (Shape.link (Shape.fan [2]) (Shape.fan [1, 3]) 0) 0) = [
      Jet1.mk (0) (0),
      Jet1.mk (-(μ 2 ^ 2 * μ 3) + μ 3 * μ 4) ((-8 : R) * (μ 2 * μ 3 ^ 2) + (-10 : R) * (μ 2 ^ 2 * μ 4) + (5 : R) * (μ 2 ^ 4) + (5 : R) * (μ 3 * μ 5) + (5 : R) * (μ 4 ^ 2)),
      Jet1.mk (μ 2 * μ 4 + -(μ 2 ^ 3) + μ 3 ^ 2) ((5 : R) * (μ 2 * μ 5) + (-20 : R) * (μ 2 ^ 2 * μ 3) + (13 : R) * (μ 3 * μ 4)),
      Jet1.mk ((2 : R) * (μ 2 * μ 3)) ((15 : R) * (μ 2 * μ 4) + (-14 : R) * (μ 2 ^ 3) + (8 : R) * (μ 3 ^ 2)),
      Jet1.mk ((2 : R) * (μ 2 ^ 2) + -(μ 4)) ((26 : R) * (μ 2 * μ 3) + (-5 : R) * (μ 5)),
      Jet1.mk ((-2 : R) * (μ 3)) ((24 : R) * (μ 2 ^ 2) + (-15 : R) * (μ 4)),
      Jet1.mk ((-2 : R) * (μ 2)) ((-19 : R) * (μ 3)),
      Jet1.mk (0) ((-21 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((11 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hl9, hl13, hc14]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  dsimp only [syzygyTotalPath6A_19, Six.tree]
  rw [hl15]
  dsimp [listMom, listMomAux, Function.comp_apply, Jet1.const]
  exact Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))

private lemma eval_syzygyTotalPath6B_19 {R : Type*} [CommRing R] {μ : ℕ → R}
    (h0 : μ 0 = 1) (h1 : μ 1 = 0) :
    listMom (Jet1.const ∘ μ) (listProbe (Jet1.const ∘ μ) Jet1.eps syzygyTotalPath6B_19.tree) =
      (Jet1.mk ((3 : R) * (μ 2 * μ 3 ^ 2) + (-2 : R) * (μ 2 * μ 6) + (3 : R) * (μ 2 ^ 2 * μ 4) + -(μ 2 ^ 4) + (-2 : R) * (μ 3 * μ 5) + -(μ 4 ^ 2) + μ 8) ((54 : R) * (μ 2 * μ 3 * μ 4) + (-21 : R) * (μ 2 * μ 7) + (28 : R) * (μ 2 ^ 2 * μ 5) + (-33 : R) * (μ 2 ^ 3 * μ 3) + (-20 : R) * (μ 3 * μ 6) + (9 : R) * (μ 3 ^ 3) + (-19 : R) * (μ 4 * μ 5) + (11 : R) * (μ 9)) : Jet1 R) := by
  have hf1 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [2]) = [
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hf2 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [1]) = [
      Jet1.mk (0) (0),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((1 : R))
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hf3 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [1, 3]) = [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc4 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl5 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan [1]) (Shape.fan [1, 3]) 0) = [
      Jet1.mk (0) (0),
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-3 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((4 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf2, hf3, hc4]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc6 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-3 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((4 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 3)) ((3 : R) * (μ 2 ^ 2) + (-4 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-3 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((4 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hq7 : listCenter (Jet1.const ∘ μ) (listMul (listV Jet1.eps) [
      Jet1.mk (-(μ 3)) ((3 : R) * (μ 2 ^ 2) + (-4 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-3 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((4 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ]) = [
      Jet1.mk (-(μ 3)) ((4 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-4 : R) * (μ 3)),
      Jet1.mk (0) ((-4 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((5 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listMul, listAdd, listScale, listV, listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl8 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [1]) (Shape.fan [1, 3]) 0) 1) = [
      Jet1.mk (0) (0),
      Jet1.mk (-(μ 3)) ((4 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-5 : R) * (μ 3)),
      Jet1.mk (0) ((-5 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((6 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf2, hl5, hc6]
    dsimp only [listCoil]
    rw [hq7]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc9 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (-(μ 3)) ((4 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-5 : R) * (μ 3)),
      Jet1.mk (0) ((-5 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((6 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (μ 2 ^ 2 + -(μ 4)) ((10 : R) * (μ 2 * μ 3) + (-6 : R) * (μ 5)),
      Jet1.mk (-(μ 3)) ((4 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-5 : R) * (μ 3)),
      Jet1.mk (0) ((-5 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((6 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl10 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan [2]) (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [1]) (Shape.fan [1, 3]) 0) 1) 0) = [
      Jet1.mk (0) (μ 2 * μ 4 + -(μ 2 ^ 3)),
      Jet1.mk (μ 2 ^ 2 + -(μ 4)) ((11 : R) * (μ 2 * μ 3) + (-6 : R) * (μ 5)),
      Jet1.mk (-(μ 3)) ((7 : R) * (μ 2 ^ 2) + (-7 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-7 : R) * (μ 3)),
      Jet1.mk (0) ((-8 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((8 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf1, hl8, hc9]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hf11 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [1, 2]) = [
      Jet1.mk (0) (0),
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc12 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 2)) ((-2 : R) * (μ 3)),
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl13 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan [1]) (Shape.fan [1, 2]) 0) = [
      Jet1.mk (0) (0),
      Jet1.mk (-(μ 2)) ((-2 : R) * (μ 3)),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf2, hf11, hc12]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc14 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (-(μ 2)) ((-2 : R) * (μ 3)),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 3)) ((2 : R) * (μ 2 ^ 2) + (-3 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-2 : R) * (μ 3)),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl15 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.link (Shape.fan [2]) (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [1]) (Shape.fan [1, 3]) 0) 1) 0) (Shape.link (Shape.fan [1]) (Shape.fan [1, 2]) 0) 0) = [
      Jet1.mk (0) (-(μ 2 * μ 3 * μ 4) + μ 2 ^ 3 * μ 3),
      Jet1.mk (-(μ 2 ^ 2 * μ 3) + μ 3 * μ 4) ((-11 : R) * (μ 2 * μ 3 ^ 2) + (-6 : R) * (μ 2 ^ 2 * μ 4) + (3 : R) * (μ 2 ^ 4) + (6 : R) * (μ 3 * μ 5) + (3 : R) * (μ 4 ^ 2)),
      Jet1.mk (μ 2 * μ 4 + -(μ 2 ^ 3) + μ 3 ^ 2) ((6 : R) * (μ 2 * μ 5) + (-22 : R) * (μ 2 ^ 2 * μ 3) + (12 : R) * (μ 3 * μ 4)),
      Jet1.mk ((2 : R) * (μ 2 * μ 3)) ((13 : R) * (μ 2 * μ 4) + (-12 : R) * (μ 2 ^ 3) + (9 : R) * (μ 3 ^ 2)),
      Jet1.mk ((2 : R) * (μ 2 ^ 2) + -(μ 4)) ((30 : R) * (μ 2 * μ 3) + (-6 : R) * (μ 5)),
      Jet1.mk ((-2 : R) * (μ 3)) ((22 : R) * (μ 2 ^ 2) + (-13 : R) * (μ 4)),
      Jet1.mk ((-2 : R) * (μ 2)) ((-20 : R) * (μ 3)),
      Jet1.mk (0) ((-21 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((11 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hl10, hl13, hc14]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  dsimp only [syzygyTotalPath6B_19, Six.tree]
  rw [hl15]
  dsimp [listMom, listMomAux, Function.comp_apply, Jet1.const]
  exact Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))

/-- **Order-19 `[t⁰]` Cancellation & `[t¹]` Separation Theorem**:
`[t⁰]` vanishes identically for all `μ` (`μ 0 = 1, μ 1 = 0`), while `[t¹]` cancels cleanly to
`μ₂² μ₅ - μ₂³ μ₃ + μ₃ μ₆ - μ₃³ - μ₄ μ₅` (non-zero at `μ = (1, 0, 0, 1, 0, 0, 0, ...)`). -/
theorem syzygyTotalPath6_19_t0_cancel_and_t1_sep {R : Type*} [CommRing R] {μ : ℕ → R}
    (h0 : μ 0 = 1) (h1 : μ 1 = 0) :
    let Δ := mom (Jet1.const ∘ μ) (probe (Jet1.const ∘ μ) Jet1.eps syzygyTotalPath6A_19.tree) -
             mom (Jet1.const ∘ μ) (probe (Jet1.const ∘ μ) Jet1.eps syzygyTotalPath6B_19.tree)
    Δ.c0 = 0 ∧
    Δ.c1 = μ 2 ^ 2 * μ 5 - μ 2 ^ 3 * μ 3 + μ 3 * μ 6 - μ 3 ^ 3 - μ 4 * μ 5 := by
  dsimp only
  rw [← listMom_listProbe_eq_mom_probe, ← listMom_listProbe_eq_mom_probe,
    eval_syzygyTotalPath6A_19 h0 h1, eval_syzygyTotalPath6B_19 h0 h1]
  constructor <;> dsimp <;> ring

/-- Order-24 cross-skeleton (`longFork` vs `symFork`) `(Grid × Spin)` collision pair. -/
def syzygyCrossLongFork24 : Six :=
  ⟨.longFork, [2], [1], [1], [2, 2], [2, 2], [1, 2], 1, 0, 0, 1, 1⟩

def syzygyCrossSymFork24 : Six :=
  ⟨.symFork, [2, 2], [1], [], [1, 2], [1, 2], [2, 2], 1, 0, 1, 0, 1⟩

private lemma eval_syzygyCrossLongFork24 {R : Type*} [CommRing R] {μ : ℕ → R}
    (h0 : μ 0 = 1) (h1 : μ 1 = 0) :
    listMom (Jet1.const ∘ μ) (listProbe (Jet1.const ∘ μ) Jet1.eps syzygyCrossLongFork24.tree) =
      (Jet1.mk ((4 : R) * (μ 2 * μ 3 * μ 4) + (-3 : R) * (μ 2 * μ 7) + (4 : R) * (μ 2 ^ 2 * μ 5) + (-4 : R) * (μ 2 ^ 3 * μ 3) + -(μ 3 * μ 6) + -(μ 4 * μ 5) + μ 9) ((62 : R) * (μ 2 * μ 3 * μ 5) + (26 : R) * (μ 2 * μ 4 ^ 2) + (-43 : R) * (μ 2 * μ 8) + (-55 : R) * (μ 2 ^ 2 * μ 3 ^ 2) + (55 : R) * (μ 2 ^ 2 * μ 6) + (-51 : R) * (μ 2 ^ 3 * μ 4) + (12 : R) * (μ 2 ^ 5) + (-21 : R) * (μ 3 * μ 7) + (16 : R) * (μ 3 ^ 2 * μ 4) + (-14 : R) * (μ 4 * μ 6) + (-6 : R) * (μ 5 ^ 2) + (15 : R) * (μ 10)) : Jet1 R) := by
  have hf1 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [1]) = [
      Jet1.mk (0) (0),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((1 : R))
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hf2 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [2]) = [
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hf3 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [1, 2]) = [
      Jet1.mk (0) (0),
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc4 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 2)) ((-2 : R) * (μ 3)),
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hq5 : listCenter (Jet1.const ∘ μ) (listMul (listV Jet1.eps) [
      Jet1.mk (-(μ 2)) ((-2 : R) * (μ 3)),
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ]) = [
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listMul, listAdd, listScale, listV, listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl6 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan [2]) (Shape.fan [1, 2]) 1) = [
      Jet1.mk (0) (μ 2 ^ 2),
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-5 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((5 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf2, hf3, hc4]
    dsimp only [listCoil]
    rw [hq5]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc7 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (μ 2 ^ 2),
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-5 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((5 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 3)) ((5 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-5 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((5 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl8 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [2]) (Shape.fan [1, 2]) 1) 0) = [
      Jet1.mk (0) (0),
      Jet1.mk (-(μ 3)) ((5 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-4 : R) * (μ 3)),
      Jet1.mk (0) ((-6 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((6 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf1, hl6, hc7]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc9 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (-(μ 3)) ((5 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-4 : R) * (μ 3)),
      Jet1.mk (0) ((-6 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((6 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (μ 2 ^ 2 + -(μ 4)) ((10 : R) * (μ 2 * μ 3) + (-6 : R) * (μ 5)),
      Jet1.mk (-(μ 3)) ((5 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-4 : R) * (μ 3)),
      Jet1.mk (0) ((-6 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((6 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl10 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [2]) (Shape.fan [1, 2]) 1) 0) 0) = [
      Jet1.mk (0) (0),
      Jet1.mk (μ 2 ^ 2 + -(μ 4)) ((10 : R) * (μ 2 * μ 3) + (-6 : R) * (μ 5)),
      Jet1.mk (-(μ 3)) ((6 : R) * (μ 2 ^ 2) + (-6 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-5 : R) * (μ 3)),
      Jet1.mk (0) ((-7 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((7 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf1, hl8, hc9]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hf11 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [2, 2]) = [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc12 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hq13 : listCenter (Jet1.const ∘ μ) (listMul (listV Jet1.eps) [
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ]) = [
      Jet1.mk (-(μ 2)) ((-4 : R) * (μ 3)),
      Jet1.mk (0) ((-3 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((4 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listMul, listAdd, listScale, listV, listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl14 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [2]) (Shape.fan [1, 2]) 1) 0) 0) (Shape.fan [2, 2]) 1) = [
      Jet1.mk (0) (0),
      Jet1.mk (μ 2 * μ 4 + -(μ 2 ^ 3)) ((6 : R) * (μ 2 * μ 5) + (-14 : R) * (μ 2 ^ 2 * μ 3) + (4 : R) * (μ 3 * μ 4)),
      Jet1.mk (μ 2 * μ 3) ((9 : R) * (μ 2 * μ 4) + (-9 : R) * (μ 2 ^ 3) + (4 : R) * (μ 3 ^ 2)),
      Jet1.mk ((2 : R) * (μ 2 ^ 2) + -(μ 4)) ((22 : R) * (μ 2 * μ 3) + (-6 : R) * (μ 5)),
      Jet1.mk (-(μ 3)) ((20 : R) * (μ 2 ^ 2) + (-10 : R) * (μ 4)),
      Jet1.mk ((-2 : R) * (μ 2)) ((-13 : R) * (μ 3)),
      Jet1.mk (0) ((-21 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((11 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hl10, hf11, hc12]
    dsimp only [listCoil]
    rw [hq13]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc15 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hq16 : listCenter (Jet1.const ∘ μ) (listMul (listV Jet1.eps) [
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ]) = [
      Jet1.mk (-(μ 2)) ((-4 : R) * (μ 3)),
      Jet1.mk (0) ((-3 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((4 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listMul, listAdd, listScale, listV, listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl17 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.link (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [2]) (Shape.fan [1, 2]) 1) 0) 0) (Shape.fan [2, 2]) 1) (Shape.fan [2, 2]) 1) = [
      Jet1.mk (0) (0),
      Jet1.mk (-(μ 2 ^ 2 * μ 4) + μ 2 ^ 4) ((-8 : R) * (μ 2 * μ 3 * μ 4) + (-6 : R) * (μ 2 ^ 2 * μ 5) + (18 : R) * (μ 2 ^ 3 * μ 3)),
      Jet1.mk (-(μ 2 ^ 2 * μ 3)) ((-8 : R) * (μ 2 * μ 3 ^ 2) + (-12 : R) * (μ 2 ^ 2 * μ 4) + (12 : R) * (μ 2 ^ 4)),
      Jet1.mk ((2 : R) * (μ 2 * μ 4) + (-3 : R) * (μ 2 ^ 3)) ((12 : R) * (μ 2 * μ 5) + (-47 : R) * (μ 2 ^ 2 * μ 3) + (8 : R) * (μ 3 * μ 4)),
      Jet1.mk ((2 : R) * (μ 2 * μ 3)) ((26 : R) * (μ 2 * μ 4) + (-39 : R) * (μ 2 ^ 3) + (8 : R) * (μ 3 ^ 2)),
      Jet1.mk ((4 : R) * (μ 2 ^ 2) + -(μ 4)) ((50 : R) * (μ 2 * μ 3) + (-6 : R) * (μ 5)),
      Jet1.mk (-(μ 3)) ((55 : R) * (μ 2 ^ 2) + (-14 : R) * (μ 4)),
      Jet1.mk ((-3 : R) * (μ 2)) ((-21 : R) * (μ 3)),
      Jet1.mk (0) ((-43 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((15 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hl14, hf11, hc15]
    dsimp only [listCoil]
    rw [hq16]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  dsimp only [syzygyCrossLongFork24, Six.tree]
  rw [hl17]
  dsimp [listMom, listMomAux, Function.comp_apply, Jet1.const]
  exact Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))

private lemma eval_syzygyCrossSymFork24 {R : Type*} [CommRing R] {μ : ℕ → R}
    (h0 : μ 0 = 1) (h1 : μ 1 = 0) :
    listMom (Jet1.const ∘ μ) (listProbe (Jet1.const ∘ μ) Jet1.eps syzygyCrossSymFork24.tree) =
      (Jet1.mk ((4 : R) * (μ 2 * μ 3 * μ 4) + (-3 : R) * (μ 2 * μ 7) + (4 : R) * (μ 2 ^ 2 * μ 5) + (-4 : R) * (μ 2 ^ 3 * μ 3) + -(μ 3 * μ 6) + -(μ 4 * μ 5) + μ 9) ((63 : R) * (μ 2 * μ 3 * μ 5) + (26 : R) * (μ 2 * μ 4 ^ 2) + (-43 : R) * (μ 2 * μ 8) + (-56 : R) * (μ 2 ^ 2 * μ 3 ^ 2) + (55 : R) * (μ 2 ^ 2 * μ 6) + (-51 : R) * (μ 2 ^ 3 * μ 4) + (12 : R) * (μ 2 ^ 5) + (-21 : R) * (μ 3 * μ 7) + (15 : R) * (μ 3 ^ 2 * μ 4) + (-14 : R) * (μ 4 * μ 6) + (-6 : R) * (μ 5 ^ 2) + (15 : R) * (μ 10)) : Jet1 R) := by
  have hf1 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan []) = [
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((1 : R))
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hf2 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [1]) = [
      Jet1.mk (0) (0),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((1 : R))
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hf3 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [2, 2]) = [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc4 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hq5 : listCenter (Jet1.const ∘ μ) (listMul (listV Jet1.eps) [
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ]) = [
      Jet1.mk (-(μ 2)) ((-4 : R) * (μ 3)),
      Jet1.mk (0) ((-3 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((4 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listMul, listAdd, listScale, listV, listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl6 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan [1]) (Shape.fan [2, 2]) 1) = [
      Jet1.mk (0) (0),
      Jet1.mk (-(μ 2)) ((-4 : R) * (μ 3)),
      Jet1.mk (0) ((-4 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((5 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf2, hf3, hc4]
    dsimp only [listCoil]
    rw [hq5]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc7 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (-(μ 2)) ((-4 : R) * (μ 3)),
      Jet1.mk (0) ((-4 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((5 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 3)) ((4 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-4 : R) * (μ 3)),
      Jet1.mk (0) ((-4 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((5 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl8 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan []) (Shape.link (Shape.fan [1]) (Shape.fan [2, 2]) 1) 0) = [
      Jet1.mk (-(μ 3)) ((4 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-5 : R) * (μ 3)),
      Jet1.mk (0) ((-5 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((6 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf1, hl6, hc7]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hf9 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [1, 2]) = [
      Jet1.mk (0) (0),
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc10 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hq11 : listCenter (Jet1.const ∘ μ) (listMul (listV Jet1.eps) [
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ]) = [
      Jet1.mk (-(μ 2)) ((-4 : R) * (μ 3)),
      Jet1.mk (0) ((-3 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((4 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listMul, listAdd, listScale, listV, listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl12 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan [1, 2]) (Shape.fan [2, 2]) 1) = [
      Jet1.mk (0) (0),
      Jet1.mk (0) (μ 2 ^ 2),
      Jet1.mk (-(μ 2)) ((-4 : R) * (μ 3)),
      Jet1.mk (0) ((-6 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((6 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf9, hf3, hc10]
    dsimp only [listCoil]
    rw [hq11]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc13 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (0) (μ 2 ^ 2),
      Jet1.mk (-(μ 2)) ((-4 : R) * (μ 3)),
      Jet1.mk (0) ((-6 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((6 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (μ 2 ^ 2 + -(μ 4)) ((10 : R) * (μ 2 * μ 3) + (-6 : R) * (μ 5)),
      Jet1.mk (0) (μ 2 ^ 2),
      Jet1.mk (-(μ 2)) ((-4 : R) * (μ 3)),
      Jet1.mk (0) ((-6 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((6 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl14 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.link (Shape.fan []) (Shape.link (Shape.fan [1]) (Shape.fan [2, 2]) 1) 0) (Shape.link (Shape.fan [1, 2]) (Shape.fan [2, 2]) 1) 0) = [
      Jet1.mk (-(μ 2 ^ 2 * μ 3) + μ 3 * μ 4) ((-10 : R) * (μ 2 * μ 3 ^ 2) + (-9 : R) * (μ 2 ^ 2 * μ 4) + (4 : R) * (μ 2 ^ 4) + (6 : R) * (μ 3 * μ 5) + (5 : R) * (μ 4 ^ 2)),
      Jet1.mk (μ 2 * μ 4 + -(μ 2 ^ 3)) ((6 : R) * (μ 2 * μ 5) + (-16 : R) * (μ 2 ^ 2 * μ 3) + (5 : R) * (μ 3 * μ 4)),
      Jet1.mk (μ 2 * μ 3) ((10 : R) * (μ 2 * μ 4) + (-10 : R) * (μ 2 ^ 3) + (4 : R) * (μ 3 ^ 2)),
      Jet1.mk ((2 : R) * (μ 2 ^ 2) + -(μ 4)) ((25 : R) * (μ 2 * μ 3) + (-6 : R) * (μ 5)),
      Jet1.mk (-(μ 3)) ((22 : R) * (μ 2 ^ 2) + (-11 : R) * (μ 4)),
      Jet1.mk ((-2 : R) * (μ 2)) ((-15 : R) * (μ 3)),
      Jet1.mk (0) ((-23 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((12 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hl8, hl12, hc13]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc15 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 2)) ((-2 : R) * (μ 3)),
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hq16 : listCenter (Jet1.const ∘ μ) (listMul (listV Jet1.eps) [
      Jet1.mk (-(μ 2)) ((-2 : R) * (μ 3)),
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ]) = [
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listMul, listAdd, listScale, listV, listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl17 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.link (Shape.link (Shape.fan []) (Shape.link (Shape.fan [1]) (Shape.fan [2, 2]) 1) 0) (Shape.link (Shape.fan [1, 2]) (Shape.fan [2, 2]) 1) 0) (Shape.fan [1, 2]) 1) = [
      Jet1.mk (-(μ 2 * μ 3 * μ 4) + μ 2 ^ 3 * μ 3) ((-6 : R) * (μ 2 * μ 3 * μ 5) + (-5 : R) * (μ 2 * μ 4 ^ 2) + (13 : R) * (μ 2 ^ 2 * μ 3 ^ 2) + (9 : R) * (μ 2 ^ 3 * μ 4) + (-4 : R) * (μ 2 ^ 5) + (-3 : R) * (μ 3 ^ 2 * μ 4)),
      Jet1.mk (-(μ 2 ^ 2 * μ 4) + μ 2 ^ 4) ((-10 : R) * (μ 2 * μ 3 * μ 4) + (-6 : R) * (μ 2 ^ 2 * μ 5) + (21 : R) * (μ 2 ^ 3 * μ 3)),
      Jet1.mk ((-2 : R) * (μ 2 ^ 2 * μ 3) + μ 3 * μ 4) ((-17 : R) * (μ 2 * μ 3 ^ 2) + (-21 : R) * (μ 2 ^ 2 * μ 4) + (16 : R) * (μ 2 ^ 4) + (6 : R) * (μ 3 * μ 5) + (5 : R) * (μ 4 ^ 2)),
      Jet1.mk ((2 : R) * (μ 2 * μ 4) + (-3 : R) * (μ 2 ^ 3)) ((12 : R) * (μ 2 * μ 5) + (-52 : R) * (μ 2 ^ 2 * μ 3) + (11 : R) * (μ 3 * μ 4)),
      Jet1.mk ((2 : R) * (μ 2 * μ 3)) ((26 : R) * (μ 2 * μ 4) + (-39 : R) * (μ 2 ^ 3) + (7 : R) * (μ 3 ^ 2)),
      Jet1.mk ((4 : R) * (μ 2 ^ 2) + -(μ 4)) ((51 : R) * (μ 2 * μ 3) + (-6 : R) * (μ 5)),
      Jet1.mk (-(μ 3)) ((55 : R) * (μ 2 ^ 2) + (-14 : R) * (μ 4)),
      Jet1.mk ((-3 : R) * (μ 2)) ((-21 : R) * (μ 3)),
      Jet1.mk (0) ((-43 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((15 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hl14, hf9, hc15]
    dsimp only [listCoil]
    rw [hq16]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  dsimp only [syzygyCrossSymFork24, Six.tree]
  rw [hl17]
  dsimp [listMom, listMomAux, Function.comp_apply, Jet1.const]
  exact Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))

/-- **Order-24 Cross-Skeleton (`longFork` vs `symFork`) `[t⁰]` Cancellation & `[t¹]` Separation**:
`[t⁰]` vanishes identically across the two distinct 6-hub skeletons, while `[t¹]` cancels to
`μ₃ (μ₂² μ₃ - μ₂ μ₅ + μ₃ μ₄)`. -/
theorem syzygyCrossSkeleton24_t0_cancel_and_t1_sep {R : Type*} [CommRing R] {μ : ℕ → R}
    (h0 : μ 0 = 1) (h1 : μ 1 = 0) :
    let Δ := mom (Jet1.const ∘ μ) (probe (Jet1.const ∘ μ) Jet1.eps syzygyCrossLongFork24.tree) -
             mom (Jet1.const ∘ μ) (probe (Jet1.const ∘ μ) Jet1.eps syzygyCrossSymFork24.tree)
    Δ.c0 = 0 ∧
    Δ.c1 = μ 3 * (μ 2 ^ 2 * μ 3 - μ 2 * μ 5 + μ 3 * μ 4) := by
  dsimp only
  rw [← listMom_listProbe_eq_mom_probe, ← listMom_listProbe_eq_mom_probe,
    eval_syzygyCrossLongFork24 h0 h1, eval_syzygyCrossSymFork24 h0 h1]
  constructor <;> dsimp <;> ring

/-- Order-24 simultaneous three-channel (`Spin × Percolation × Grid`) annihilation pair. -/
def syzygyUltimatePath6A_24 : Six :=
  ⟨.path6, [1], [2], [2, 2], [2, 2], [1, 2], [2, 2], 0, 0, 0, 0, 0⟩

def syzygyUltimatePath6B_24 : Six :=
  ⟨.path6, [2], [1], [2, 2], [2, 2], [2, 2], [1, 2], 0, 0, 0, 0, 0⟩

private lemma eval_syzygyUltimatePath6A_24 {R : Type*} [CommRing R] {μ : ℕ → R}
    (h0 : μ 0 = 1) (h1 : μ 1 = 0) :
    listMom (Jet1.const ∘ μ) (listProbe (Jet1.const ∘ μ) Jet1.eps syzygyUltimatePath6A_24.tree) =
      (Jet1.mk (μ 2 * μ 3 * μ 5 + (3 : R) * (μ 2 * μ 4 ^ 2) + (-2 : R) * (μ 2 * μ 8) + -(μ 2 ^ 2 * μ 3 ^ 2) + (3 : R) * (μ 2 ^ 2 * μ 6) + (-4 : R) * (μ 2 ^ 3 * μ 4) + μ 2 ^ 5 + -(μ 3 * μ 7) + μ 3 ^ 2 * μ 4 + (-2 : R) * (μ 4 * μ 6) + μ 10) ((37 : R) * (μ 2 * μ 3 * μ 6) + (-8 : R) * (μ 2 * μ 3 ^ 3) + (48 : R) * (μ 2 * μ 4 * μ 5) + (-31 : R) * (μ 2 * μ 9) + (-74 : R) * (μ 2 ^ 2 * μ 3 * μ 4) + (42 : R) * (μ 2 ^ 2 * μ 7) + (-41 : R) * (μ 2 ^ 3 * μ 5) + (34 : R) * (μ 2 ^ 4 * μ 3) + (17 : R) * (μ 3 * μ 4 ^ 2) + (-15 : R) * (μ 3 * μ 8) + (7 : R) * (μ 3 ^ 2 * μ 5) + (-21 : R) * (μ 4 * μ 7) + (-11 : R) * (μ 5 * μ 6) + (14 : R) * (μ 11)) : Jet1 R) := by
  have hf1 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [2, 2]) = [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hf2 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [2]) = [
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hf3 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [1]) = [
      Jet1.mk (0) (0),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((1 : R))
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc4 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl5 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan [1]) (Shape.fan [2, 2]) 0) = [
      Jet1.mk (0) (0),
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-3 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((4 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf3, hf1, hc4]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc6 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-3 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((4 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 3)) ((3 : R) * (μ 2 ^ 2) + (-4 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-3 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((4 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl7 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan [2]) (Shape.link (Shape.fan [1]) (Shape.fan [2, 2]) 0) 0) = [
      Jet1.mk (0) (μ 2 * μ 3),
      Jet1.mk (-(μ 3)) ((4 : R) * (μ 2 ^ 2) + (-4 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-5 : R) * (μ 3)),
      Jet1.mk (0) ((-6 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((6 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf2, hl5, hc6]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc8 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (μ 2 * μ 3),
      Jet1.mk (-(μ 3)) ((4 : R) * (μ 2 ^ 2) + (-4 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-5 : R) * (μ 3)),
      Jet1.mk (0) ((-6 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((6 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (μ 2 ^ 2 + -(μ 4)) ((11 : R) * (μ 2 * μ 3) + (-6 : R) * (μ 5)),
      Jet1.mk (-(μ 3)) ((4 : R) * (μ 2 ^ 2) + (-4 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-5 : R) * (μ 3)),
      Jet1.mk (0) ((-6 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((6 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl9 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan [2, 2]) (Shape.link (Shape.fan [2]) (Shape.link (Shape.fan [1]) (Shape.fan [2, 2]) 0) 0) 0) = [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((2 : R) * (μ 2 * μ 4) + (-2 : R) * (μ 2 ^ 3)),
      Jet1.mk (μ 2 ^ 2 + -(μ 4)) ((13 : R) * (μ 2 * μ 3) + (-6 : R) * (μ 5)),
      Jet1.mk (-(μ 3)) ((9 : R) * (μ 2 ^ 2) + (-7 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-8 : R) * (μ 3)),
      Jet1.mk (0) ((-11 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((9 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf1, hl7, hc8]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hf10 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [1, 2]) = [
      Jet1.mk (0) (0),
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc11 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 2)) ((-2 : R) * (μ 3)),
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl12 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan [2, 2]) (Shape.fan [1, 2]) 0) = [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((2 : R) * (μ 2 ^ 2)),
      Jet1.mk (-(μ 2)) ((-2 : R) * (μ 3)),
      Jet1.mk (0) ((-6 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((5 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf1, hf10, hc11]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc13 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((2 : R) * (μ 2 ^ 2)),
      Jet1.mk (-(μ 2)) ((-2 : R) * (μ 3)),
      Jet1.mk (0) ((-6 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((5 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (μ 2 ^ 2 + -(μ 4)) ((8 : R) * (μ 2 * μ 3) + (-5 : R) * (μ 5)),
      Jet1.mk (0) ((2 : R) * (μ 2 ^ 2)),
      Jet1.mk (-(μ 2)) ((-2 : R) * (μ 3)),
      Jet1.mk (0) ((-6 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((5 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl14 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.link (Shape.fan [2, 2]) (Shape.link (Shape.fan [2]) (Shape.link (Shape.fan [1]) (Shape.fan [2, 2]) 0) 0) 0) (Shape.link (Shape.fan [2, 2]) (Shape.fan [1, 2]) 0) 0) = [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((-2 : R) * (μ 2 * μ 4 ^ 2) + (4 : R) * (μ 2 ^ 3 * μ 4) + (-2 : R) * (μ 2 ^ 5)),
      Jet1.mk ((-2 : R) * (μ 2 ^ 2 * μ 4) + μ 2 ^ 4 + μ 4 ^ 2) ((-21 : R) * (μ 2 * μ 3 * μ 4) + (-11 : R) * (μ 2 ^ 2 * μ 5) + (21 : R) * (μ 2 ^ 3 * μ 3) + (11 : R) * (μ 4 * μ 5)),
      Jet1.mk (-(μ 2 ^ 2 * μ 3) + μ 3 * μ 4) ((-8 : R) * (μ 2 * μ 3 ^ 2) + (-20 : R) * (μ 2 ^ 2 * μ 4) + (13 : R) * (μ 2 ^ 4) + (5 : R) * (μ 3 * μ 5) + (7 : R) * (μ 4 ^ 2)),
      Jet1.mk ((2 : R) * (μ 2 * μ 4) + (-2 : R) * (μ 2 ^ 3)) ((11 : R) * (μ 2 * μ 5) + (-33 : R) * (μ 2 ^ 2 * μ 3) + (10 : R) * (μ 3 * μ 4)),
      Jet1.mk (μ 2 * μ 3) ((26 : R) * (μ 2 * μ 4) + (-30 : R) * (μ 2 ^ 3) + (2 : R) * (μ 3 ^ 2)),
      Jet1.mk ((3 : R) * (μ 2 ^ 2) + (-2 : R) * (μ 4)) ((37 : R) * (μ 2 * μ 3) + (-11 : R) * (μ 5)),
      Jet1.mk (-(μ 3)) ((42 : R) * (μ 2 ^ 2) + (-21 : R) * (μ 4)),
      Jet1.mk ((-2 : R) * (μ 2)) ((-15 : R) * (μ 3)),
      Jet1.mk (0) ((-31 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((14 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hl9, hl12, hc13]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  dsimp only [syzygyUltimatePath6A_24, Six.tree]
  rw [hl14]
  dsimp [listMom, listMomAux, Function.comp_apply, Jet1.const]
  exact Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))

private lemma eval_syzygyUltimatePath6B_24 {R : Type*} [CommRing R] {μ : ℕ → R}
    (h0 : μ 0 = 1) (h1 : μ 1 = 0) :
    listMom (Jet1.const ∘ μ) (listProbe (Jet1.const ∘ μ) Jet1.eps syzygyUltimatePath6B_24.tree) =
      (Jet1.mk (μ 2 * μ 3 * μ 5 + (3 : R) * (μ 2 * μ 4 ^ 2) + (-2 : R) * (μ 2 * μ 8) + -(μ 2 ^ 2 * μ 3 ^ 2) + (3 : R) * (μ 2 ^ 2 * μ 6) + (-4 : R) * (μ 2 ^ 3 * μ 4) + μ 2 ^ 5 + -(μ 3 * μ 7) + μ 3 ^ 2 * μ 4 + (-2 : R) * (μ 4 * μ 6) + μ 10) ((36 : R) * (μ 2 * μ 3 * μ 6) + (-10 : R) * (μ 2 * μ 3 ^ 3) + (48 : R) * (μ 2 * μ 4 * μ 5) + (-31 : R) * (μ 2 * μ 9) + (-71 : R) * (μ 2 ^ 2 * μ 3 * μ 4) + (42 : R) * (μ 2 ^ 2 * μ 7) + (-41 : R) * (μ 2 ^ 3 * μ 5) + (33 : R) * (μ 2 ^ 4 * μ 3) + (16 : R) * (μ 3 * μ 4 ^ 2) + (-15 : R) * (μ 3 * μ 8) + (9 : R) * (μ 3 ^ 2 * μ 5) + (-21 : R) * (μ 4 * μ 7) + (-11 : R) * (μ 5 * μ 6) + (14 : R) * (μ 11)) : Jet1 R) := by
  have hf1 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [2, 2]) = [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hf2 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [1]) = [
      Jet1.mk (0) (0),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((1 : R))
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hf3 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [2]) = [
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hf4 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.fan [1, 2]) = [
      Jet1.mk (0) (0),
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet1.const, Jet1.eps]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc5 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 2)) ((-2 : R) * (μ 3)),
      Jet1.mk (0) (-(μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((2 : R)),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl6 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan [2]) (Shape.fan [1, 2]) 0) = [
      Jet1.mk (0) (μ 2 ^ 2),
      Jet1.mk (-(μ 2)) ((-2 : R) * (μ 3)),
      Jet1.mk (0) ((-4 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((4 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf3, hf4, hc5]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc7 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (μ 2 ^ 2),
      Jet1.mk (-(μ 2)) ((-2 : R) * (μ 3)),
      Jet1.mk (0) ((-4 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((4 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 3)) ((4 : R) * (μ 2 ^ 2) + (-4 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-2 : R) * (μ 3)),
      Jet1.mk (0) ((-4 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((4 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl8 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [2]) (Shape.fan [1, 2]) 0) 0) = [
      Jet1.mk (0) (0),
      Jet1.mk (-(μ 3)) ((4 : R) * (μ 2 ^ 2) + (-4 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-5 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((5 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf2, hl6, hc7]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc9 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (-(μ 3)) ((4 : R) * (μ 2 ^ 2) + (-4 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-5 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((5 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (μ 2 ^ 2 + -(μ 4)) ((8 : R) * (μ 2 * μ 3) + (-5 : R) * (μ 5)),
      Jet1.mk (-(μ 3)) ((4 : R) * (μ 2 ^ 2) + (-4 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-5 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((5 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl10 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan [2, 2]) (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [2]) (Shape.fan [1, 2]) 0) 0) 0) = [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((2 : R) * (μ 2 * μ 4) + (-2 : R) * (μ 2 ^ 3)),
      Jet1.mk (μ 2 ^ 2 + -(μ 4)) ((10 : R) * (μ 2 * μ 3) + (-5 : R) * (μ 5)),
      Jet1.mk (-(μ 3)) ((9 : R) * (μ 2 ^ 2) + (-7 : R) * (μ 4)),
      Jet1.mk (-(μ 2)) ((-6 : R) * (μ 3)),
      Jet1.mk (0) ((-10 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((8 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf1, hl8, hc9]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc11 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-2 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((3 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl12 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.fan [2, 2]) (Shape.fan [2, 2]) 0) = [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((2 : R) * (μ 2 ^ 2)),
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-7 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((6 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hf1, hc11]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hc13 : listCenter (Jet1.const ∘ μ) [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((2 : R) * (μ 2 ^ 2)),
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-7 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((6 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] = [
      Jet1.mk (μ 2 ^ 2 + -(μ 4)) ((10 : R) * (μ 2 * μ 3) + (-6 : R) * (μ 5)),
      Jet1.mk (0) ((2 : R) * (μ 2 ^ 2)),
      Jet1.mk (-(μ 2)) ((-3 : R) * (μ 3)),
      Jet1.mk (0) ((-7 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((6 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet1.const]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  have hl14 : listProbe (Jet1.const ∘ μ) Jet1.eps (Shape.link (Shape.link (Shape.fan [2, 2]) (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [2]) (Shape.fan [1, 2]) 0) 0) 0) (Shape.link (Shape.fan [2, 2]) (Shape.fan [2, 2]) 0) 0) = [
      Jet1.mk (0) (0),
      Jet1.mk (0) ((-2 : R) * (μ 2 * μ 4 ^ 2) + (4 : R) * (μ 2 ^ 3 * μ 4) + (-2 : R) * (μ 2 ^ 5)),
      Jet1.mk ((-2 : R) * (μ 2 ^ 2 * μ 4) + μ 2 ^ 4 + μ 4 ^ 2) ((-20 : R) * (μ 2 * μ 3 * μ 4) + (-11 : R) * (μ 2 ^ 2 * μ 5) + (20 : R) * (μ 2 ^ 3 * μ 3) + (11 : R) * (μ 4 * μ 5)),
      Jet1.mk (-(μ 2 ^ 2 * μ 3) + μ 3 * μ 4) ((-10 : R) * (μ 2 * μ 3 ^ 2) + (-20 : R) * (μ 2 ^ 2 * μ 4) + (13 : R) * (μ 2 ^ 4) + (6 : R) * (μ 3 * μ 5) + (7 : R) * (μ 4 ^ 2)),
      Jet1.mk ((2 : R) * (μ 2 * μ 4) + (-2 : R) * (μ 2 ^ 3)) ((11 : R) * (μ 2 * μ 5) + (-31 : R) * (μ 2 ^ 2 * μ 3) + (9 : R) * (μ 3 * μ 4)),
      Jet1.mk (μ 2 * μ 3) ((26 : R) * (μ 2 * μ 4) + (-30 : R) * (μ 2 ^ 3) + (3 : R) * (μ 3 ^ 2)),
      Jet1.mk ((3 : R) * (μ 2 ^ 2) + (-2 : R) * (μ 4)) ((36 : R) * (μ 2 * μ 3) + (-11 : R) * (μ 5)),
      Jet1.mk (-(μ 3)) ((42 : R) * (μ 2 ^ 2) + (-21 : R) * (μ 4)),
      Jet1.mk ((-2 : R) * (μ 2)) ((-15 : R) * (μ 3)),
      Jet1.mk (0) ((-31 : R) * (μ 2)),
      Jet1.mk ((1 : R)) (0),
      Jet1.mk (0) ((14 : R)),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0),
      Jet1.mk (0) (0)
    ] := by
    rw [listProbe_link, hl10, hl12, hc13]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))) ?_
    rfl
  dsimp only [syzygyUltimatePath6B_24, Six.tree]
  rw [hl14]
  dsimp [listMom, listMomAux, Function.comp_apply, Jet1.const]
  exact Jet1.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet1.zero_c0, Jet1.zero_c1, Jet1.one_c0, Jet1.one_c1, Jet1.add_c0, Jet1.add_c1, Jet1.sub_c0, Jet1.sub_c1, Jet1.neg_c0, Jet1.neg_c1, Jet1.mul_c0, Jet1.mul_c1]); (try ring))

/-- **Order-24 Three-Channel Annihilation Resolution at `[t¹]`**:
`[t⁰]` vanishes identically, while `[t¹]` separates the pair via
`μ₃ (μ₂⁴ - 3 μ₂² μ₄ + 2 μ₂ μ₃² + μ₂ μ₆ - 2 μ₃ μ₅ + μ₄²)`. -/
theorem syzygyUltimatePath6_24_t0_cancel_and_t1_sep {R : Type*} [CommRing R] {μ : ℕ → R}
    (h0 : μ 0 = 1) (h1 : μ 1 = 0) :
    let Δ := mom (Jet1.const ∘ μ) (probe (Jet1.const ∘ μ) Jet1.eps syzygyUltimatePath6A_24.tree) -
             mom (Jet1.const ∘ μ) (probe (Jet1.const ∘ μ) Jet1.eps syzygyUltimatePath6B_24.tree)
    Δ.c0 = 0 ∧
    Δ.c1 = μ 3 * (μ 2 ^ 4 - 3 * μ 2 ^ 2 * μ 4 + 2 * μ 2 * μ 3 ^ 2 +
                  μ 2 * μ 6 - 2 * μ 3 * μ 5 + μ 4 ^ 2) := by
  dsimp only
  rw [← listMom_listProbe_eq_mom_probe, ← listMom_listProbe_eq_mom_probe,
    eval_syzygyUltimatePath6A_24 h0 h1, eval_syzygyUltimatePath6B_24 h0 h1]
  constructor <;> dsimp <;> ring

/-- Order-24 fourth-order Hankel syzygy pair (Pair 1 of the 19.75M-tree `n ≤ 24` audit):
identical hubs `({1,2}, {1}, {2}, {1}, {2}, {1,2})` with non-reversal gaps
`(2, 0, 1, 2, 1)` vs `(2, 1, 2, 0, 1)`. -/
def syzygyHankelPath6A_24 : Six :=
  ⟨.path6, [1], [2], [1], [2], [1, 2], [1, 2], 2, 0, 1, 2, 1⟩

def syzygyHankelPath6B_24 : Six :=
  ⟨.path6, [1], [2], [1], [2], [1, 2], [1, 2], 2, 1, 2, 0, 1⟩

private lemma eval_syzygyHankelPath6A_24 {R : Type*} [CommRing R] {μ : ℕ → R}
    (h0 : μ 0 = 1) (h1 : μ 1 = 0) :
    listMom (Jet4.const ∘ μ) (listProbe (Jet4.const ∘ μ) Jet4.eps syzygyHankelPath6A_24.tree) =
      (Jet4.mk ((3 : R) * (μ 2 * μ 3 ^ 2) + (-2 : R) * (μ 2 * μ 6) + (3 : R) * (μ 2 ^ 2 * μ 4) + -(μ 2 ^ 4) + (-2 : R) * (μ 3 * μ 5) + -(μ 4 ^ 2) + μ 8) ((84 : R) * (μ 2 * μ 3 * μ 4) + (-32 : R) * (μ 2 * μ 7) + (45 : R) * (μ 2 ^ 2 * μ 5) + (-55 : R) * (μ 2 ^ 3 * μ 3) + (-29 : R) * (μ 3 * μ 6) + (13 : R) * (μ 3 ^ 3) + (-29 : R) * (μ 4 * μ 5) + (16 : R) * (μ 9)) ((585 : R) * (μ 2 * μ 3 * μ 5) + (288 : R) * (μ 2 * μ 4 ^ 2) + (-242 : R) * (μ 2 * μ 8) + (-526 : R) * (μ 2 ^ 2 * μ 3 ^ 2) + (327 : R) * (μ 2 ^ 2 * μ 6) + (-378 : R) * (μ 2 ^ 3 * μ 4) + (87 : R) * (μ 2 ^ 5) + (-204 : R) * (μ 3 * μ 7) + (257 : R) * (μ 3 ^ 2 * μ 4) + (-202 : R) * (μ 4 * μ 6) + (-102 : R) * (μ 5 ^ 2) + (120 : R) * (μ 10)) ((2613 : R) * (μ 2 * μ 3 * μ 6) + (-1361 : R) * (μ 2 * μ 3 ^ 3) + (2547 : R) * (μ 2 * μ 4 * μ 5) + (-1148 : R) * (μ 2 * μ 9) + (-4529 : R) * (μ 2 ^ 2 * μ 3 * μ 4) + (1511 : R) * (μ 2 ^ 2 * μ 7) + (-1690 : R) * (μ 2 ^ 3 * μ 5) + (1764 : R) * (μ 2 ^ 4 * μ 3) + (1072 : R) * (μ 3 * μ 4 ^ 2) + (-916 : R) * (μ 3 * μ 8) + (1105 : R) * (μ 3 ^ 2 * μ 5) + (-887 : R) * (μ 4 * μ 7) + (-899 : R) * (μ 5 * μ 6) + (560 : R) * (μ 11)) ((8287 : R) * (μ 2 * μ 3 * μ 7) + (-12157 : R) * (μ 2 * μ 3 ^ 2 * μ 4) + (8027 : R) * (μ 2 * μ 4 * μ 6) + (3980 : R) * (μ 2 * μ 5 ^ 2) + (-3822 : R) * (μ 2 * μ 10) + (-14103 : R) * (μ 2 ^ 2 * μ 3 * μ 5) + (-6919 : R) * (μ 2 ^ 2 * μ 4 ^ 2) + (4947 : R) * (μ 2 ^ 2 * μ 8) + (9852 : R) * (μ 2 ^ 3 * μ 3 ^ 2) + (-5419 : R) * (μ 2 ^ 3 * μ 6) + (5449 : R) * (μ 2 ^ 4 * μ 4) + (-965 : R) * (μ 2 ^ 6) + (6465 : R) * (μ 3 * μ 4 * μ 5) + (-2908 : R) * (μ 3 * μ 9) + (3389 : R) * (μ 3 ^ 2 * μ 6) + (-881 : R) * (μ 3 ^ 4) + (-2742 : R) * (μ 4 * μ 8) + (1032 : R) * (μ 4 ^ 3) + (-2770 : R) * (μ 5 * μ 7) + (-1408 : R) * (μ 6 ^ 2) + (1820 : R) * (μ 12)) : Jet4 R) := by
  have hf1 : listProbe (Jet4.const ∘ μ) Jet4.eps (Shape.fan [1]) = [
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk ((1 : R)) (0) (0) (0) (0),
      Jet4.mk (0) ((1 : R)) (0) (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet4.const, Jet4.eps]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hf2 : listProbe (Jet4.const ∘ μ) Jet4.eps (Shape.fan [2]) = [
      Jet4.mk (0) (-(μ 2)) (0) (0) (0),
      Jet4.mk ((1 : R)) (0) (-(μ 2)) (0) (0),
      Jet4.mk (0) ((2 : R)) (0) (0) (0),
      Jet4.mk (0) (0) ((1 : R)) (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet4.const, Jet4.eps]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hf3 : listProbe (Jet4.const ∘ μ) Jet4.eps (Shape.fan [1, 2]) = [
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (-(μ 2)) (0) (0) (0),
      Jet4.mk ((1 : R)) (0) (-(μ 2)) (0) (0),
      Jet4.mk (0) ((2 : R)) (0) (0) (0),
      Jet4.mk (0) (0) ((1 : R)) (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet4.const, Jet4.eps]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hc4 : listCenter (Jet4.const ∘ μ) [
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (-(μ 2)) (0) (0) (0),
      Jet4.mk ((1 : R)) (0) (-(μ 2)) (0) (0),
      Jet4.mk (0) ((2 : R)) (0) (0) (0),
      Jet4.mk (0) (0) ((1 : R)) (0) (0)
    ] = [
      Jet4.mk (-(μ 2)) ((-2 : R) * (μ 3)) (μ 2 ^ 2 + -(μ 4)) (0) (0),
      Jet4.mk (0) (-(μ 2)) (0) (0) (0),
      Jet4.mk ((1 : R)) (0) (-(μ 2)) (0) (0),
      Jet4.mk (0) ((2 : R)) (0) (0) (0),
      Jet4.mk (0) (0) ((1 : R)) (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hq5 : listCenter (Jet4.const ∘ μ) (listMul (listV Jet4.eps) [
      Jet4.mk (-(μ 2)) ((-2 : R) * (μ 3)) (μ 2 ^ 2 + -(μ 4)) (0) (0),
      Jet4.mk (0) (-(μ 2)) (0) (0) (0),
      Jet4.mk ((1 : R)) (0) (-(μ 2)) (0) (0),
      Jet4.mk (0) ((2 : R)) (0) (0) (0),
      Jet4.mk (0) (0) ((1 : R)) (0) (0)
    ]) = [
      Jet4.mk (-(μ 2)) ((-3 : R) * (μ 3)) ((2 : R) * (μ 2 ^ 2) + (-3 : R) * (μ 4)) (μ 2 * μ 3 + -(μ 5)) (0),
      Jet4.mk (0) ((-2 : R) * (μ 2)) ((-2 : R) * (μ 3)) (μ 2 ^ 2 + -(μ 4)) (0),
      Jet4.mk ((1 : R)) (0) ((-2 : R) * (μ 2)) (0) (0),
      Jet4.mk (0) ((3 : R)) (0) (-(μ 2)) (0),
      Jet4.mk (0) (0) ((3 : R)) (0) (0),
      Jet4.mk (0) (0) (0) ((1 : R)) (0)
    ] := by
    dsimp [listMul, listAdd, listScale, listV, listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const, Jet4.eps]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hq6 : listCenter (Jet4.const ∘ μ) (listMul (listV Jet4.eps) [
      Jet4.mk (-(μ 2)) ((-3 : R) * (μ 3)) ((2 : R) * (μ 2 ^ 2) + (-3 : R) * (μ 4)) (μ 2 * μ 3 + -(μ 5)) (0),
      Jet4.mk (0) ((-2 : R) * (μ 2)) ((-2 : R) * (μ 3)) (μ 2 ^ 2 + -(μ 4)) (0),
      Jet4.mk ((1 : R)) (0) ((-2 : R) * (μ 2)) (0) (0),
      Jet4.mk (0) ((3 : R)) (0) (-(μ 2)) (0),
      Jet4.mk (0) (0) ((3 : R)) (0) (0),
      Jet4.mk (0) (0) (0) ((1 : R)) (0)
    ]) = [
      Jet4.mk (-(μ 2)) ((-4 : R) * (μ 3)) ((4 : R) * (μ 2 ^ 2) + (-6 : R) * (μ 4)) ((5 : R) * (μ 2 * μ 3) + (-4 : R) * (μ 5)) ((2 : R) * (μ 2 * μ 4) + -(μ 2 ^ 3) + -(μ 6)),
      Jet4.mk (0) ((-3 : R) * (μ 2)) ((-5 : R) * (μ 3)) ((3 : R) * (μ 2 ^ 2) + (-4 : R) * (μ 4)) (μ 2 * μ 3 + -(μ 5)),
      Jet4.mk ((1 : R)) (0) ((-4 : R) * (μ 2)) ((-2 : R) * (μ 3)) (μ 2 ^ 2 + -(μ 4)),
      Jet4.mk (0) ((4 : R)) (0) ((-3 : R) * (μ 2)) (0),
      Jet4.mk (0) (0) ((6 : R)) (0) (-(μ 2)),
      Jet4.mk (0) (0) (0) ((4 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((1 : R))
    ] := by
    dsimp [listMul, listAdd, listScale, listV, listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const, Jet4.eps]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hl7 : listProbe (Jet4.const ∘ μ) Jet4.eps (Shape.link (Shape.fan [1]) (Shape.fan [1, 2]) 2) = [
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (-(μ 2)) ((-4 : R) * (μ 3)) ((4 : R) * (μ 2 ^ 2) + (-6 : R) * (μ 4)) ((5 : R) * (μ 2 * μ 3) + (-4 : R) * (μ 5)) ((2 : R) * (μ 2 * μ 4) + -(μ 2 ^ 3) + -(μ 6)),
      Jet4.mk (0) ((-4 : R) * (μ 2)) ((-9 : R) * (μ 3)) ((7 : R) * (μ 2 ^ 2) + (-10 : R) * (μ 4)) ((6 : R) * (μ 2 * μ 3) + (-5 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-7 : R) * (μ 2)) ((-7 : R) * (μ 3)) ((4 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet4.mk (0) ((5 : R)) (0) ((-7 : R) * (μ 2)) ((-2 : R) * (μ 3)),
      Jet4.mk (0) (0) ((10 : R)) (0) ((-4 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((10 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((5 : R)),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    rw [listProbe_link, hf1, hf3, hc4]
    dsimp only [listCoil]
    rw [hq5]
    rw [hq6]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hc8 : listCenter (Jet4.const ∘ μ) [
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (-(μ 2)) ((-4 : R) * (μ 3)) ((4 : R) * (μ 2 ^ 2) + (-6 : R) * (μ 4)) ((5 : R) * (μ 2 * μ 3) + (-4 : R) * (μ 5)) ((2 : R) * (μ 2 * μ 4) + -(μ 2 ^ 3) + -(μ 6)),
      Jet4.mk (0) ((-4 : R) * (μ 2)) ((-9 : R) * (μ 3)) ((7 : R) * (μ 2 ^ 2) + (-10 : R) * (μ 4)) ((6 : R) * (μ 2 * μ 3) + (-5 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-7 : R) * (μ 2)) ((-7 : R) * (μ 3)) ((4 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet4.mk (0) ((5 : R)) (0) ((-7 : R) * (μ 2)) ((-2 : R) * (μ 3)),
      Jet4.mk (0) (0) ((10 : R)) (0) ((-4 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((10 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((5 : R)),
      Jet4.mk (0) (0) (0) (0) (0)
    ] = [
      Jet4.mk (-(μ 3)) ((4 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)) ((16 : R) * (μ 2 * μ 3) + (-10 : R) * (μ 5)) ((17 : R) * (μ 2 * μ 4) + (-7 : R) * (μ 2 ^ 3) + (7 : R) * (μ 3 ^ 2) + (-10 : R) * (μ 6)) ((9 : R) * (μ 2 * μ 5) + (-10 : R) * (μ 2 ^ 2 * μ 3) + (7 : R) * (μ 3 * μ 4) + (-5 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-4 : R) * (μ 3)) ((4 : R) * (μ 2 ^ 2) + (-6 : R) * (μ 4)) ((5 : R) * (μ 2 * μ 3) + (-4 : R) * (μ 5)) ((2 : R) * (μ 2 * μ 4) + -(μ 2 ^ 3) + -(μ 6)),
      Jet4.mk (0) ((-4 : R) * (μ 2)) ((-9 : R) * (μ 3)) ((7 : R) * (μ 2 ^ 2) + (-10 : R) * (μ 4)) ((6 : R) * (μ 2 * μ 3) + (-5 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-7 : R) * (μ 2)) ((-7 : R) * (μ 3)) ((4 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet4.mk (0) ((5 : R)) (0) ((-7 : R) * (μ 2)) ((-2 : R) * (μ 3)),
      Jet4.mk (0) (0) ((10 : R)) (0) ((-4 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((10 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((5 : R)),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hl9 : listProbe (Jet4.const ∘ μ) Jet4.eps (Shape.link (Shape.fan [2]) (Shape.link (Shape.fan [1]) (Shape.fan [1, 2]) 2) 0) = [
      Jet4.mk (0) (μ 2 * μ 3) ((5 : R) * (μ 2 * μ 4) + (-4 : R) * (μ 2 ^ 3)) ((10 : R) * (μ 2 * μ 5) + (-16 : R) * (μ 2 ^ 2 * μ 3)) ((-7 : R) * (μ 2 * μ 3 ^ 2) + (10 : R) * (μ 2 * μ 6) + (-17 : R) * (μ 2 ^ 2 * μ 4) + (7 : R) * (μ 2 ^ 4)),
      Jet4.mk (-(μ 3)) ((5 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)) ((21 : R) * (μ 2 * μ 3) + (-10 : R) * (μ 5)) ((28 : R) * (μ 2 * μ 4) + (-15 : R) * (μ 2 ^ 3) + (7 : R) * (μ 3 ^ 2) + (-10 : R) * (μ 6)) ((23 : R) * (μ 2 * μ 5) + (-31 : R) * (μ 2 ^ 2 * μ 3) + (7 : R) * (μ 3 * μ 4) + (-5 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-6 : R) * (μ 3)) ((17 : R) * (μ 2 ^ 2) + (-16 : R) * (μ 4)) ((50 : R) * (μ 2 * μ 3) + (-24 : R) * (μ 5)) ((52 : R) * (μ 2 * μ 4) + (-26 : R) * (μ 2 ^ 3) + (14 : R) * (μ 3 ^ 2) + (-21 : R) * (μ 6)),
      Jet4.mk (0) ((-7 : R) * (μ 2)) ((-18 : R) * (μ 3)) ((30 : R) * (μ 2 ^ 2) + (-27 : R) * (μ 4)) ((48 : R) * (μ 2 * μ 3) + (-23 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-22 : R) * (μ 2)) ((-29 : R) * (μ 3)) ((36 : R) * (μ 2 ^ 2) + (-31 : R) * (μ 4)),
      Jet4.mk (0) ((7 : R)) (0) ((-40 : R) * (μ 2)) ((-25 : R) * (μ 3)),
      Jet4.mk (0) (0) ((21 : R)) (0) ((-45 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((35 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((35 : R)),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    rw [listProbe_link, hf2, hl7, hc8]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hc10 : listCenter (Jet4.const ∘ μ) [
      Jet4.mk (0) (μ 2 * μ 3) ((5 : R) * (μ 2 * μ 4) + (-4 : R) * (μ 2 ^ 3)) ((10 : R) * (μ 2 * μ 5) + (-16 : R) * (μ 2 ^ 2 * μ 3)) ((-7 : R) * (μ 2 * μ 3 ^ 2) + (10 : R) * (μ 2 * μ 6) + (-17 : R) * (μ 2 ^ 2 * μ 4) + (7 : R) * (μ 2 ^ 4)),
      Jet4.mk (-(μ 3)) ((5 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)) ((21 : R) * (μ 2 * μ 3) + (-10 : R) * (μ 5)) ((28 : R) * (μ 2 * μ 4) + (-15 : R) * (μ 2 ^ 3) + (7 : R) * (μ 3 ^ 2) + (-10 : R) * (μ 6)) ((23 : R) * (μ 2 * μ 5) + (-31 : R) * (μ 2 ^ 2 * μ 3) + (7 : R) * (μ 3 * μ 4) + (-5 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-6 : R) * (μ 3)) ((17 : R) * (μ 2 ^ 2) + (-16 : R) * (μ 4)) ((50 : R) * (μ 2 * μ 3) + (-24 : R) * (μ 5)) ((52 : R) * (μ 2 * μ 4) + (-26 : R) * (μ 2 ^ 3) + (14 : R) * (μ 3 ^ 2) + (-21 : R) * (μ 6)),
      Jet4.mk (0) ((-7 : R) * (μ 2)) ((-18 : R) * (μ 3)) ((30 : R) * (μ 2 ^ 2) + (-27 : R) * (μ 4)) ((48 : R) * (μ 2 * μ 3) + (-23 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-22 : R) * (μ 2)) ((-29 : R) * (μ 3)) ((36 : R) * (μ 2 ^ 2) + (-31 : R) * (μ 4)),
      Jet4.mk (0) ((7 : R)) (0) ((-40 : R) * (μ 2)) ((-25 : R) * (μ 3)),
      Jet4.mk (0) (0) ((21 : R)) (0) ((-45 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((35 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((35 : R)),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0)
    ] = [
      Jet4.mk (μ 2 ^ 2 + -(μ 4)) ((13 : R) * (μ 2 * μ 3) + (-7 : R) * (μ 5)) ((38 : R) * (μ 2 * μ 4) + (-17 : R) * (μ 2 ^ 3) + (18 : R) * (μ 3 ^ 2) + (-21 : R) * (μ 6)) ((64 : R) * (μ 2 * μ 5) + (-80 : R) * (μ 2 ^ 2 * μ 3) + (56 : R) * (μ 3 * μ 4) + (-35 : R) * (μ 7)) ((-62 : R) * (μ 2 * μ 3 ^ 2) + (66 : R) * (μ 2 * μ 6) + (-88 : R) * (μ 2 ^ 2 * μ 4) + (26 : R) * (μ 2 ^ 4) + (48 : R) * (μ 3 * μ 5) + (31 : R) * (μ 4 ^ 2) + (-35 : R) * (μ 8)),
      Jet4.mk (-(μ 3)) ((5 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)) ((21 : R) * (μ 2 * μ 3) + (-10 : R) * (μ 5)) ((28 : R) * (μ 2 * μ 4) + (-15 : R) * (μ 2 ^ 3) + (7 : R) * (μ 3 ^ 2) + (-10 : R) * (μ 6)) ((23 : R) * (μ 2 * μ 5) + (-31 : R) * (μ 2 ^ 2 * μ 3) + (7 : R) * (μ 3 * μ 4) + (-5 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-6 : R) * (μ 3)) ((17 : R) * (μ 2 ^ 2) + (-16 : R) * (μ 4)) ((50 : R) * (μ 2 * μ 3) + (-24 : R) * (μ 5)) ((52 : R) * (μ 2 * μ 4) + (-26 : R) * (μ 2 ^ 3) + (14 : R) * (μ 3 ^ 2) + (-21 : R) * (μ 6)),
      Jet4.mk (0) ((-7 : R) * (μ 2)) ((-18 : R) * (μ 3)) ((30 : R) * (μ 2 ^ 2) + (-27 : R) * (μ 4)) ((48 : R) * (μ 2 * μ 3) + (-23 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-22 : R) * (μ 2)) ((-29 : R) * (μ 3)) ((36 : R) * (μ 2 ^ 2) + (-31 : R) * (μ 4)),
      Jet4.mk (0) ((7 : R)) (0) ((-40 : R) * (μ 2)) ((-25 : R) * (μ 3)),
      Jet4.mk (0) (0) ((21 : R)) (0) ((-45 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((35 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((35 : R)),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hq11 : listCenter (Jet4.const ∘ μ) (listMul (listV Jet4.eps) [
      Jet4.mk (μ 2 ^ 2 + -(μ 4)) ((13 : R) * (μ 2 * μ 3) + (-7 : R) * (μ 5)) ((38 : R) * (μ 2 * μ 4) + (-17 : R) * (μ 2 ^ 3) + (18 : R) * (μ 3 ^ 2) + (-21 : R) * (μ 6)) ((64 : R) * (μ 2 * μ 5) + (-80 : R) * (μ 2 ^ 2 * μ 3) + (56 : R) * (μ 3 * μ 4) + (-35 : R) * (μ 7)) ((-62 : R) * (μ 2 * μ 3 ^ 2) + (66 : R) * (μ 2 * μ 6) + (-88 : R) * (μ 2 ^ 2 * μ 4) + (26 : R) * (μ 2 ^ 4) + (48 : R) * (μ 3 * μ 5) + (31 : R) * (μ 4 ^ 2) + (-35 : R) * (μ 8)),
      Jet4.mk (-(μ 3)) ((5 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)) ((21 : R) * (μ 2 * μ 3) + (-10 : R) * (μ 5)) ((28 : R) * (μ 2 * μ 4) + (-15 : R) * (μ 2 ^ 3) + (7 : R) * (μ 3 ^ 2) + (-10 : R) * (μ 6)) ((23 : R) * (μ 2 * μ 5) + (-31 : R) * (μ 2 ^ 2 * μ 3) + (7 : R) * (μ 3 * μ 4) + (-5 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-6 : R) * (μ 3)) ((17 : R) * (μ 2 ^ 2) + (-16 : R) * (μ 4)) ((50 : R) * (μ 2 * μ 3) + (-24 : R) * (μ 5)) ((52 : R) * (μ 2 * μ 4) + (-26 : R) * (μ 2 ^ 3) + (14 : R) * (μ 3 ^ 2) + (-21 : R) * (μ 6)),
      Jet4.mk (0) ((-7 : R) * (μ 2)) ((-18 : R) * (μ 3)) ((30 : R) * (μ 2 ^ 2) + (-27 : R) * (μ 4)) ((48 : R) * (μ 2 * μ 3) + (-23 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-22 : R) * (μ 2)) ((-29 : R) * (μ 3)) ((36 : R) * (μ 2 ^ 2) + (-31 : R) * (μ 4)),
      Jet4.mk (0) ((7 : R)) (0) ((-40 : R) * (μ 2)) ((-25 : R) * (μ 3)),
      Jet4.mk (0) (0) ((21 : R)) (0) ((-45 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((35 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((35 : R)),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0)
    ]) = [
      Jet4.mk (μ 2 ^ 2 + -(μ 4)) ((15 : R) * (μ 2 * μ 3) + (-8 : R) * (μ 5)) ((50 : R) * (μ 2 * μ 4) + (-22 : R) * (μ 2 ^ 3) + (24 : R) * (μ 3 ^ 2) + (-28 : R) * (μ 6)) ((96 : R) * (μ 2 * μ 5) + (-118 : R) * (μ 2 ^ 2 * μ 3) + (90 : R) * (μ 3 * μ 4) + (-56 : R) * (μ 7)) ((-119 : R) * (μ 2 * μ 3 ^ 2) + (116 : R) * (μ 2 * μ 6) + (-146 : R) * (μ 2 ^ 2 * μ 4) + (41 : R) * (μ 2 ^ 4) + (101 : R) * (μ 3 * μ 5) + (58 : R) * (μ 4 ^ 2) + (-70 : R) * (μ 8)),
      Jet4.mk (-(μ 3)) ((6 : R) * (μ 2 ^ 2) + (-6 : R) * (μ 4)) ((34 : R) * (μ 2 * μ 3) + (-17 : R) * (μ 5)) ((66 : R) * (μ 2 * μ 4) + (-32 : R) * (μ 2 ^ 3) + (25 : R) * (μ 3 ^ 2) + (-31 : R) * (μ 6)) ((87 : R) * (μ 2 * μ 5) + (-111 : R) * (μ 2 ^ 2 * μ 3) + (63 : R) * (μ 3 * μ 4) + (-40 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-7 : R) * (μ 3)) ((22 : R) * (μ 2 ^ 2) + (-21 : R) * (μ 4)) ((71 : R) * (μ 2 * μ 3) + (-34 : R) * (μ 5)) ((80 : R) * (μ 2 * μ 4) + (-41 : R) * (μ 2 ^ 3) + (21 : R) * (μ 3 ^ 2) + (-31 : R) * (μ 6)),
      Jet4.mk (0) ((-8 : R) * (μ 2)) ((-24 : R) * (μ 3)) ((47 : R) * (μ 2 ^ 2) + (-43 : R) * (μ 4)) ((98 : R) * (μ 2 * μ 3) + (-47 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-29 : R) * (μ 2)) ((-47 : R) * (μ 3)) ((66 : R) * (μ 2 ^ 2) + (-58 : R) * (μ 4)),
      Jet4.mk (0) ((8 : R)) (0) ((-62 : R) * (μ 2)) ((-54 : R) * (μ 3)),
      Jet4.mk (0) (0) ((28 : R)) (0) ((-85 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((56 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((70 : R)),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    dsimp [listMul, listAdd, listScale, listV, listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const, Jet4.eps]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hl12 : listProbe (Jet4.const ∘ μ) Jet4.eps (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [2]) (Shape.link (Shape.fan [1]) (Shape.fan [1, 2]) 2) 0) 1) = [
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (μ 2 ^ 2 + -(μ 4)) ((15 : R) * (μ 2 * μ 3) + (-8 : R) * (μ 5)) ((50 : R) * (μ 2 * μ 4) + (-22 : R) * (μ 2 ^ 3) + (24 : R) * (μ 3 ^ 2) + (-28 : R) * (μ 6)) ((96 : R) * (μ 2 * μ 5) + (-118 : R) * (μ 2 ^ 2 * μ 3) + (90 : R) * (μ 3 * μ 4) + (-56 : R) * (μ 7)) ((-119 : R) * (μ 2 * μ 3 ^ 2) + (116 : R) * (μ 2 * μ 6) + (-146 : R) * (μ 2 ^ 2 * μ 4) + (41 : R) * (μ 2 ^ 4) + (101 : R) * (μ 3 * μ 5) + (58 : R) * (μ 4 ^ 2) + (-70 : R) * (μ 8)),
      Jet4.mk (-(μ 3)) ((7 : R) * (μ 2 ^ 2) + (-7 : R) * (μ 4)) ((49 : R) * (μ 2 * μ 3) + (-25 : R) * (μ 5)) ((116 : R) * (μ 2 * μ 4) + (-54 : R) * (μ 2 ^ 3) + (49 : R) * (μ 3 ^ 2) + (-59 : R) * (μ 6)) ((183 : R) * (μ 2 * μ 5) + (-229 : R) * (μ 2 ^ 2 * μ 3) + (153 : R) * (μ 3 * μ 4) + (-96 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-8 : R) * (μ 3)) ((28 : R) * (μ 2 ^ 2) + (-27 : R) * (μ 4)) ((105 : R) * (μ 2 * μ 3) + (-51 : R) * (μ 5)) ((146 : R) * (μ 2 * μ 4) + (-73 : R) * (μ 2 ^ 3) + (46 : R) * (μ 3 ^ 2) + (-62 : R) * (μ 6)),
      Jet4.mk (0) ((-9 : R) * (μ 2)) ((-31 : R) * (μ 3)) ((69 : R) * (μ 2 ^ 2) + (-64 : R) * (μ 4)) ((169 : R) * (μ 2 * μ 3) + (-81 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-37 : R) * (μ 2)) ((-71 : R) * (μ 3)) ((113 : R) * (μ 2 ^ 2) + (-101 : R) * (μ 4)),
      Jet4.mk (0) ((9 : R)) (0) ((-91 : R) * (μ 2)) ((-101 : R) * (μ 3)),
      Jet4.mk (0) (0) ((36 : R)) (0) ((-147 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((84 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((126 : R)),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    rw [listProbe_link, hf1, hl9, hc10]
    dsimp only [listCoil]
    rw [hq11]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hc13 : listCenter (Jet4.const ∘ μ) [
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (-(μ 2)) (0) (0) (0),
      Jet4.mk ((1 : R)) (0) (-(μ 2)) (0) (0),
      Jet4.mk (0) ((2 : R)) (0) (0) (0),
      Jet4.mk (0) (0) ((1 : R)) (0) (0)
    ] = [
      Jet4.mk (-(μ 2)) ((-2 : R) * (μ 3)) (μ 2 ^ 2 + -(μ 4)) (0) (0),
      Jet4.mk (0) (-(μ 2)) (0) (0) (0),
      Jet4.mk ((1 : R)) (0) (-(μ 2)) (0) (0),
      Jet4.mk (0) ((2 : R)) (0) (0) (0),
      Jet4.mk (0) (0) ((1 : R)) (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hq14 : listCenter (Jet4.const ∘ μ) (listMul (listV Jet4.eps) [
      Jet4.mk (-(μ 2)) ((-2 : R) * (μ 3)) (μ 2 ^ 2 + -(μ 4)) (0) (0),
      Jet4.mk (0) (-(μ 2)) (0) (0) (0),
      Jet4.mk ((1 : R)) (0) (-(μ 2)) (0) (0),
      Jet4.mk (0) ((2 : R)) (0) (0) (0),
      Jet4.mk (0) (0) ((1 : R)) (0) (0)
    ]) = [
      Jet4.mk (-(μ 2)) ((-3 : R) * (μ 3)) ((2 : R) * (μ 2 ^ 2) + (-3 : R) * (μ 4)) (μ 2 * μ 3 + -(μ 5)) (0),
      Jet4.mk (0) ((-2 : R) * (μ 2)) ((-2 : R) * (μ 3)) (μ 2 ^ 2 + -(μ 4)) (0),
      Jet4.mk ((1 : R)) (0) ((-2 : R) * (μ 2)) (0) (0),
      Jet4.mk (0) ((3 : R)) (0) (-(μ 2)) (0),
      Jet4.mk (0) (0) ((3 : R)) (0) (0),
      Jet4.mk (0) (0) (0) ((1 : R)) (0)
    ] := by
    dsimp [listMul, listAdd, listScale, listV, listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const, Jet4.eps]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hl15 : listProbe (Jet4.const ∘ μ) Jet4.eps (Shape.link (Shape.fan [2]) (Shape.fan [1, 2]) 1) = [
      Jet4.mk (0) (μ 2 ^ 2) ((3 : R) * (μ 2 * μ 3)) ((3 : R) * (μ 2 * μ 4) + (-2 : R) * (μ 2 ^ 3)) (μ 2 * μ 5 + -(μ 2 ^ 2 * μ 3)),
      Jet4.mk (-(μ 2)) ((-3 : R) * (μ 3)) ((5 : R) * (μ 2 ^ 2) + (-3 : R) * (μ 4)) ((6 : R) * (μ 2 * μ 3) + -(μ 5)) ((4 : R) * (μ 2 * μ 4) + (-3 : R) * (μ 2 ^ 3)),
      Jet4.mk (0) ((-5 : R) * (μ 2)) ((-8 : R) * (μ 3)) ((9 : R) * (μ 2 ^ 2) + (-7 : R) * (μ 4)) ((4 : R) * (μ 2 * μ 3) + (-2 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-11 : R) * (μ 2)) ((-7 : R) * (μ 3)) ((7 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet4.mk (0) ((5 : R)) (0) ((-13 : R) * (μ 2)) ((-2 : R) * (μ 3)),
      Jet4.mk (0) (0) ((10 : R)) (0) ((-8 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((10 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((5 : R)),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    rw [listProbe_link, hf2, hf3, hc13]
    dsimp only [listCoil]
    rw [hq14]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hc16 : listCenter (Jet4.const ∘ μ) [
      Jet4.mk (0) (μ 2 ^ 2) ((3 : R) * (μ 2 * μ 3)) ((3 : R) * (μ 2 * μ 4) + (-2 : R) * (μ 2 ^ 3)) (μ 2 * μ 5 + -(μ 2 ^ 2 * μ 3)),
      Jet4.mk (-(μ 2)) ((-3 : R) * (μ 3)) ((5 : R) * (μ 2 ^ 2) + (-3 : R) * (μ 4)) ((6 : R) * (μ 2 * μ 3) + -(μ 5)) ((4 : R) * (μ 2 * μ 4) + (-3 : R) * (μ 2 ^ 3)),
      Jet4.mk (0) ((-5 : R) * (μ 2)) ((-8 : R) * (μ 3)) ((9 : R) * (μ 2 ^ 2) + (-7 : R) * (μ 4)) ((4 : R) * (μ 2 * μ 3) + (-2 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-11 : R) * (μ 2)) ((-7 : R) * (μ 3)) ((7 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet4.mk (0) ((5 : R)) (0) ((-13 : R) * (μ 2)) ((-2 : R) * (μ 3)),
      Jet4.mk (0) (0) ((10 : R)) (0) ((-8 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((10 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((5 : R)),
      Jet4.mk (0) (0) (0) (0) (0)
    ] = [
      Jet4.mk (-(μ 3)) ((5 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)) ((19 : R) * (μ 2 * μ 3) + (-10 : R) * (μ 5)) ((20 : R) * (μ 2 * μ 4) + (-9 : R) * (μ 2 ^ 3) + (7 : R) * (μ 3 ^ 2) + (-10 : R) * (μ 6)) ((10 : R) * (μ 2 * μ 5) + (-11 : R) * (μ 2 ^ 2 * μ 3) + (7 : R) * (μ 3 * μ 4) + (-5 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-3 : R) * (μ 3)) ((5 : R) * (μ 2 ^ 2) + (-3 : R) * (μ 4)) ((6 : R) * (μ 2 * μ 3) + -(μ 5)) ((4 : R) * (μ 2 * μ 4) + (-3 : R) * (μ 2 ^ 3)),
      Jet4.mk (0) ((-5 : R) * (μ 2)) ((-8 : R) * (μ 3)) ((9 : R) * (μ 2 ^ 2) + (-7 : R) * (μ 4)) ((4 : R) * (μ 2 * μ 3) + (-2 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-11 : R) * (μ 2)) ((-7 : R) * (μ 3)) ((7 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet4.mk (0) ((5 : R)) (0) ((-13 : R) * (μ 2)) ((-2 : R) * (μ 3)),
      Jet4.mk (0) (0) ((10 : R)) (0) ((-8 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((10 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((5 : R)),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hq17 : listCenter (Jet4.const ∘ μ) (listMul (listV Jet4.eps) [
      Jet4.mk (-(μ 3)) ((5 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)) ((19 : R) * (μ 2 * μ 3) + (-10 : R) * (μ 5)) ((20 : R) * (μ 2 * μ 4) + (-9 : R) * (μ 2 ^ 3) + (7 : R) * (μ 3 ^ 2) + (-10 : R) * (μ 6)) ((10 : R) * (μ 2 * μ 5) + (-11 : R) * (μ 2 ^ 2 * μ 3) + (7 : R) * (μ 3 * μ 4) + (-5 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-3 : R) * (μ 3)) ((5 : R) * (μ 2 ^ 2) + (-3 : R) * (μ 4)) ((6 : R) * (μ 2 * μ 3) + -(μ 5)) ((4 : R) * (μ 2 * μ 4) + (-3 : R) * (μ 2 ^ 3)),
      Jet4.mk (0) ((-5 : R) * (μ 2)) ((-8 : R) * (μ 3)) ((9 : R) * (μ 2 ^ 2) + (-7 : R) * (μ 4)) ((4 : R) * (μ 2 * μ 3) + (-2 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-11 : R) * (μ 2)) ((-7 : R) * (μ 3)) ((7 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet4.mk (0) ((5 : R)) (0) ((-13 : R) * (μ 2)) ((-2 : R) * (μ 3)),
      Jet4.mk (0) (0) ((10 : R)) (0) ((-8 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((10 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((5 : R)),
      Jet4.mk (0) (0) (0) (0) (0)
    ]) = [
      Jet4.mk (-(μ 3)) ((6 : R) * (μ 2 ^ 2) + (-6 : R) * (μ 4)) ((27 : R) * (μ 2 * μ 3) + (-15 : R) * (μ 5)) ((34 : R) * (μ 2 * μ 4) + (-14 : R) * (μ 2 ^ 3) + (15 : R) * (μ 3 ^ 2) + (-20 : R) * (μ 6)) ((24 : R) * (μ 2 * μ 5) + (-26 : R) * (μ 2 ^ 2 * μ 3) + (21 : R) * (μ 3 * μ 4) + (-15 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-4 : R) * (μ 3)) ((10 : R) * (μ 2 ^ 2) + (-8 : R) * (μ 4)) ((25 : R) * (μ 2 * μ 3) + (-11 : R) * (μ 5)) ((24 : R) * (μ 2 * μ 4) + (-12 : R) * (μ 2 ^ 3) + (7 : R) * (μ 3 ^ 2) + (-10 : R) * (μ 6)),
      Jet4.mk (0) ((-6 : R) * (μ 2)) ((-11 : R) * (μ 3)) ((14 : R) * (μ 2 ^ 2) + (-10 : R) * (μ 4)) ((10 : R) * (μ 2 * μ 3) + (-3 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-16 : R) * (μ 2)) ((-15 : R) * (μ 3)) ((16 : R) * (μ 2 ^ 2) + (-12 : R) * (μ 4)),
      Jet4.mk (0) ((6 : R)) (0) ((-24 : R) * (μ 2)) ((-9 : R) * (μ 3)),
      Jet4.mk (0) (0) ((15 : R)) (0) ((-21 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((20 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((15 : R)),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    dsimp [listMul, listAdd, listScale, listV, listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const, Jet4.eps]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hq18 : listCenter (Jet4.const ∘ μ) (listMul (listV Jet4.eps) [
      Jet4.mk (-(μ 3)) ((6 : R) * (μ 2 ^ 2) + (-6 : R) * (μ 4)) ((27 : R) * (μ 2 * μ 3) + (-15 : R) * (μ 5)) ((34 : R) * (μ 2 * μ 4) + (-14 : R) * (μ 2 ^ 3) + (15 : R) * (μ 3 ^ 2) + (-20 : R) * (μ 6)) ((24 : R) * (μ 2 * μ 5) + (-26 : R) * (μ 2 ^ 2 * μ 3) + (21 : R) * (μ 3 * μ 4) + (-15 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-4 : R) * (μ 3)) ((10 : R) * (μ 2 ^ 2) + (-8 : R) * (μ 4)) ((25 : R) * (μ 2 * μ 3) + (-11 : R) * (μ 5)) ((24 : R) * (μ 2 * μ 4) + (-12 : R) * (μ 2 ^ 3) + (7 : R) * (μ 3 ^ 2) + (-10 : R) * (μ 6)),
      Jet4.mk (0) ((-6 : R) * (μ 2)) ((-11 : R) * (μ 3)) ((14 : R) * (μ 2 ^ 2) + (-10 : R) * (μ 4)) ((10 : R) * (μ 2 * μ 3) + (-3 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-16 : R) * (μ 2)) ((-15 : R) * (μ 3)) ((16 : R) * (μ 2 ^ 2) + (-12 : R) * (μ 4)),
      Jet4.mk (0) ((6 : R)) (0) ((-24 : R) * (μ 2)) ((-9 : R) * (μ 3)),
      Jet4.mk (0) (0) ((15 : R)) (0) ((-21 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((20 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((15 : R)),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0)
    ]) = [
      Jet4.mk (-(μ 3)) ((7 : R) * (μ 2 ^ 2) + (-7 : R) * (μ 4)) ((37 : R) * (μ 2 * μ 3) + (-21 : R) * (μ 5)) ((58 : R) * (μ 2 * μ 4) + (-24 : R) * (μ 2 ^ 3) + (26 : R) * (μ 3 ^ 2) + (-35 : R) * (μ 6)) ((59 : R) * (μ 2 * μ 5) + (-65 : R) * (μ 2 ^ 2 * μ 3) + (46 : R) * (μ 3 * μ 4) + (-35 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-5 : R) * (μ 3)) ((16 : R) * (μ 2 ^ 2) + (-14 : R) * (μ 4)) ((52 : R) * (μ 2 * μ 3) + (-26 : R) * (μ 5)) ((58 : R) * (μ 2 * μ 4) + (-26 : R) * (μ 2 ^ 3) + (22 : R) * (μ 3 ^ 2) + (-30 : R) * (μ 6)),
      Jet4.mk (0) ((-7 : R) * (μ 2)) ((-15 : R) * (μ 3)) ((24 : R) * (μ 2 ^ 2) + (-18 : R) * (μ 4)) ((35 : R) * (μ 2 * μ 3) + (-14 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-22 : R) * (μ 2)) ((-26 : R) * (μ 3)) ((30 : R) * (μ 2 ^ 2) + (-22 : R) * (μ 4)),
      Jet4.mk (0) ((7 : R)) (0) ((-40 : R) * (μ 2)) ((-24 : R) * (μ 3)),
      Jet4.mk (0) (0) ((21 : R)) (0) ((-45 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((35 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((35 : R)),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    dsimp [listMul, listAdd, listScale, listV, listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const, Jet4.eps]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hl19 : listProbe (Jet4.const ∘ μ) Jet4.eps (Shape.link (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [2]) (Shape.link (Shape.fan [1]) (Shape.fan [1, 2]) 2) 0) 1) (Shape.link (Shape.fan [2]) (Shape.fan [1, 2]) 1) 2) = [
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (-(μ 2 ^ 2 * μ 3) + μ 3 * μ 4) ((-15 : R) * (μ 2 * μ 3 ^ 2) + (-14 : R) * (μ 2 ^ 2 * μ 4) + (7 : R) * (μ 2 ^ 4) + (8 : R) * (μ 3 * μ 5) + (7 : R) * (μ 4 ^ 2)) ((-192 : R) * (μ 2 * μ 3 * μ 4) + (-77 : R) * (μ 2 ^ 2 * μ 5) + (164 : R) * (μ 2 ^ 3 * μ 3) + (28 : R) * (μ 3 * μ 6) + (-24 : R) * (μ 3 ^ 3) + (77 : R) * (μ 4 * μ 5)) ((-707 : R) * (μ 2 * μ 3 * μ 5) + (-408 : R) * (μ 2 * μ 4 ^ 2) + (867 : R) * (μ 2 ^ 2 * μ 3 ^ 2) + (-231 : R) * (μ 2 ^ 2 * μ 6) + (586 : R) * (μ 2 ^ 3 * μ 4) + (-178 : R) * (μ 2 ^ 5) + (56 : R) * (μ 3 * μ 7) + (-284 : R) * (μ 3 ^ 2 * μ 4) + (231 : R) * (μ 4 * μ 6) + (168 : R) * (μ 5 ^ 2)) ((-1677 : R) * (μ 2 * μ 3 * μ 6) + (1397 : R) * (μ 2 * μ 3 ^ 3) + (-2245 : R) * (μ 2 * μ 4 * μ 5) + (4433 : R) * (μ 2 ^ 2 * μ 3 * μ 4) + (-427 : R) * (μ 2 ^ 2 * μ 7) + (1385 : R) * (μ 2 ^ 3 * μ 5) + (-2106 : R) * (μ 2 ^ 4 * μ 3) + (-734 : R) * (μ 3 * μ 4 ^ 2) + (70 : R) * (μ 3 * μ 8) + (-813 : R) * (μ 3 ^ 2 * μ 5) + (427 : R) * (μ 4 * μ 7) + (868 : R) * (μ 5 * μ 6)),
      Jet4.mk (μ 2 * μ 4 + -(μ 2 ^ 3) + μ 3 ^ 2) ((8 : R) * (μ 2 * μ 5) + (-34 : R) * (μ 2 ^ 2 * μ 3) + (19 : R) * (μ 3 * μ 4)) ((-185 : R) * (μ 2 * μ 3 ^ 2) + (28 : R) * (μ 2 * μ 6) + (-178 : R) * (μ 2 ^ 2 * μ 4) + (87 : R) * (μ 2 ^ 4) + (86 : R) * (μ 3 * μ 5) + (63 : R) * (μ 4 ^ 2)) ((-1378 : R) * (μ 2 * μ 3 * μ 4) + (56 : R) * (μ 2 * μ 7) + (-572 : R) * (μ 2 ^ 2 * μ 5) + (1200 : R) * (μ 2 ^ 3 * μ 3) + (234 : R) * (μ 3 * μ 6) + (-195 : R) * (μ 3 ^ 3) + (460 : R) * (μ 4 * μ 5)) ((-3583 : R) * (μ 2 * μ 3 * μ 5) + (-2034 : R) * (μ 2 * μ 4 ^ 2) + (70 : R) * (μ 2 * μ 8) + (4527 : R) * (μ 2 ^ 2 * μ 3 ^ 2) + (-1252 : R) * (μ 2 ^ 2 * μ 6) + (3102 : R) * (μ 2 ^ 3 * μ 4) + (-965 : R) * (μ 2 ^ 5) + (411 : R) * (μ 3 * μ 7) + (-1532 : R) * (μ 3 ^ 2 * μ 4) + (1080 : R) * (μ 4 * μ 6) + (733 : R) * (μ 5 ^ 2)),
      Jet4.mk ((2 : R) * (μ 2 * μ 3)) ((21 : R) * (μ 2 * μ 4) + (-21 : R) * (μ 2 ^ 3) + (13 : R) * (μ 3 ^ 2)) ((102 : R) * (μ 2 * μ 5) + (-341 : R) * (μ 2 ^ 2 * μ 3) + (147 : R) * (μ 3 * μ 4)) ((-1166 : R) * (μ 2 * μ 3 ^ 2) + (290 : R) * (μ 2 * μ 6) + (-1161 : R) * (μ 2 ^ 2 * μ 4) + (564 : R) * (μ 2 ^ 4) + (490 : R) * (μ 3 * μ 5) + (305 : R) * (μ 4 ^ 2)) ((-5916 : R) * (μ 2 * μ 3 * μ 4) + (523 : R) * (μ 2 * μ 7) + (-2647 : R) * (μ 2 ^ 2 * μ 5) + (5325 : R) * (μ 2 ^ 3 * μ 3) + (1087 : R) * (μ 3 * μ 6) + (-881 : R) * (μ 3 ^ 3) + (1614 : R) * (μ 4 * μ 5)),
      Jet4.mk ((2 : R) * (μ 2 ^ 2) + -(μ 4)) ((44 : R) * (μ 2 * μ 3) + (-8 : R) * (μ 5)) ((225 : R) * (μ 2 * μ 4) + (-200 : R) * (μ 2 ^ 3) + (110 : R) * (μ 3 ^ 2) + (-28 : R) * (μ 6)) ((713 : R) * (μ 2 * μ 5) + (-1990 : R) * (μ 2 ^ 2 * μ 3) + (767 : R) * (μ 3 * μ 4) + (-56 : R) * (μ 7)) ((-4709 : R) * (μ 2 * μ 3 ^ 2) + (1552 : R) * (μ 2 * μ 6) + (-4885 : R) * (μ 2 ^ 2 * μ 4) + (2347 : R) * (μ 2 ^ 4) + (1893 : R) * (μ 3 * μ 5) + (1032 : R) * (μ 4 ^ 2) + (-70 : R) * (μ 8)),
      Jet4.mk ((-2 : R) * (μ 3)) ((37 : R) * (μ 2 ^ 2) + (-21 : R) * (μ 4)) ((397 : R) * (μ 2 * μ 3) + (-102 : R) * (μ 5)) ((1374 : R) * (μ 2 * μ 4) + (-1118 : R) * (μ 2 ^ 3) + (615 : R) * (μ 3 ^ 2) + (-290 : R) * (μ 6)) ((3247 : R) * (μ 2 * μ 5) + (-7873 : R) * (μ 2 ^ 2 * μ 3) + (2958 : R) * (μ 3 * μ 4) + (-523 : R) * (μ 7)),
      Jet4.mk ((-2 : R) * (μ 2)) ((-29 : R) * (μ 3)) ((299 : R) * (μ 2 ^ 2) + (-174 : R) * (μ 4)) ((2089 : R) * (μ 2 * μ 3) + (-609 : R) * (μ 5)) ((5395 : R) * (μ 2 * μ 4) + (-4167 : R) * (μ 2 ^ 3) + (2302 : R) * (μ 3 ^ 2) + (-1408 : R) * (μ 6)),
      Jet4.mk (0) ((-32 : R) * (μ 2)) ((-204 : R) * (μ 3)) ((1455 : R) * (μ 2 ^ 2) + (-831 : R) * (μ 4)) ((7353 : R) * (μ 2 * μ 3) + (-2247 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-242 : R) * (μ 2)) ((-916 : R) * (μ 3)) ((4877 : R) * (μ 2 ^ 2) + (-2672 : R) * (μ 4)),
      Jet4.mk (0) ((16 : R)) (0) ((-1148 : R) * (μ 2)) ((-2908 : R) * (μ 3)),
      Jet4.mk (0) (0) ((120 : R)) (0) ((-3822 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((560 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((1820 : R)),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    rw [listProbe_link, hl12, hl15, hc16]
    dsimp only [listCoil]
    rw [hq17]
    rw [hq18]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  dsimp only [syzygyHankelPath6A_24, Six.tree]
  rw [hl19]
  dsimp [listMom, listMomAux, Function.comp_apply, Jet4.const]
  exact Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))

private lemma eval_syzygyHankelPath6B_24 {R : Type*} [CommRing R] {μ : ℕ → R}
    (h0 : μ 0 = 1) (h1 : μ 1 = 0) :
    listMom (Jet4.const ∘ μ) (listProbe (Jet4.const ∘ μ) Jet4.eps syzygyHankelPath6B_24.tree) =
      (Jet4.mk ((3 : R) * (μ 2 * μ 3 ^ 2) + (-2 : R) * (μ 2 * μ 6) + (3 : R) * (μ 2 ^ 2 * μ 4) + -(μ 2 ^ 4) + (-2 : R) * (μ 3 * μ 5) + -(μ 4 ^ 2) + μ 8) ((84 : R) * (μ 2 * μ 3 * μ 4) + (-32 : R) * (μ 2 * μ 7) + (45 : R) * (μ 2 ^ 2 * μ 5) + (-55 : R) * (μ 2 ^ 3 * μ 3) + (-29 : R) * (μ 3 * μ 6) + (13 : R) * (μ 3 ^ 3) + (-29 : R) * (μ 4 * μ 5) + (16 : R) * (μ 9)) ((585 : R) * (μ 2 * μ 3 * μ 5) + (288 : R) * (μ 2 * μ 4 ^ 2) + (-242 : R) * (μ 2 * μ 8) + (-526 : R) * (μ 2 ^ 2 * μ 3 ^ 2) + (327 : R) * (μ 2 ^ 2 * μ 6) + (-378 : R) * (μ 2 ^ 3 * μ 4) + (87 : R) * (μ 2 ^ 5) + (-204 : R) * (μ 3 * μ 7) + (257 : R) * (μ 3 ^ 2 * μ 4) + (-202 : R) * (μ 4 * μ 6) + (-102 : R) * (μ 5 ^ 2) + (120 : R) * (μ 10)) ((2613 : R) * (μ 2 * μ 3 * μ 6) + (-1361 : R) * (μ 2 * μ 3 ^ 3) + (2547 : R) * (μ 2 * μ 4 * μ 5) + (-1148 : R) * (μ 2 * μ 9) + (-4529 : R) * (μ 2 ^ 2 * μ 3 * μ 4) + (1511 : R) * (μ 2 ^ 2 * μ 7) + (-1690 : R) * (μ 2 ^ 3 * μ 5) + (1764 : R) * (μ 2 ^ 4 * μ 3) + (1072 : R) * (μ 3 * μ 4 ^ 2) + (-916 : R) * (μ 3 * μ 8) + (1105 : R) * (μ 3 ^ 2 * μ 5) + (-887 : R) * (μ 4 * μ 7) + (-899 : R) * (μ 5 * μ 6) + (560 : R) * (μ 11)) ((8287 : R) * (μ 2 * μ 3 * μ 7) + (-12166 : R) * (μ 2 * μ 3 ^ 2 * μ 4) + (8030 : R) * (μ 2 * μ 4 * μ 6) + (3977 : R) * (μ 2 * μ 5 ^ 2) + (-3822 : R) * (μ 2 * μ 10) + (-14097 : R) * (μ 2 ^ 2 * μ 3 * μ 5) + (-6916 : R) * (μ 2 ^ 2 * μ 4 ^ 2) + (4947 : R) * (μ 2 ^ 2 * μ 8) + (9852 : R) * (μ 2 ^ 3 * μ 3 ^ 2) + (-5422 : R) * (μ 2 ^ 3 * μ 6) + (5449 : R) * (μ 2 ^ 4 * μ 4) + (-965 : R) * (μ 2 ^ 6) + (6471 : R) * (μ 3 * μ 4 * μ 5) + (-2908 : R) * (μ 3 * μ 9) + (3386 : R) * (μ 3 ^ 2 * μ 6) + (-878 : R) * (μ 3 ^ 4) + (-2742 : R) * (μ 4 * μ 8) + (1029 : R) * (μ 4 ^ 3) + (-2770 : R) * (μ 5 * μ 7) + (-1408 : R) * (μ 6 ^ 2) + (1820 : R) * (μ 12)) : Jet4 R) := by
  have hf1 : listProbe (Jet4.const ∘ μ) Jet4.eps (Shape.fan [1]) = [
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk ((1 : R)) (0) (0) (0) (0),
      Jet4.mk (0) ((1 : R)) (0) (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet4.const, Jet4.eps]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hf2 : listProbe (Jet4.const ∘ μ) Jet4.eps (Shape.fan [2]) = [
      Jet4.mk (0) (-(μ 2)) (0) (0) (0),
      Jet4.mk ((1 : R)) (0) (-(μ 2)) (0) (0),
      Jet4.mk (0) ((2 : R)) (0) (0) (0),
      Jet4.mk (0) (0) ((1 : R)) (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet4.const, Jet4.eps]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hf3 : listProbe (Jet4.const ∘ μ) Jet4.eps (Shape.fan [1, 2]) = [
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (-(μ 2)) (0) (0) (0),
      Jet4.mk ((1 : R)) (0) (-(μ 2)) (0) (0),
      Jet4.mk (0) ((2 : R)) (0) (0) (0),
      Jet4.mk (0) (0) ((1 : R)) (0) (0)
    ] := by
    dsimp [listProbe, listCoil, listCenter, listMom, listMomAux, listMul, listAdd, listScale, listV, listX, Function.comp_apply, Jet4.const, Jet4.eps]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hc4 : listCenter (Jet4.const ∘ μ) [
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (-(μ 2)) (0) (0) (0),
      Jet4.mk ((1 : R)) (0) (-(μ 2)) (0) (0),
      Jet4.mk (0) ((2 : R)) (0) (0) (0),
      Jet4.mk (0) (0) ((1 : R)) (0) (0)
    ] = [
      Jet4.mk (-(μ 2)) ((-2 : R) * (μ 3)) (μ 2 ^ 2 + -(μ 4)) (0) (0),
      Jet4.mk (0) (-(μ 2)) (0) (0) (0),
      Jet4.mk ((1 : R)) (0) (-(μ 2)) (0) (0),
      Jet4.mk (0) ((2 : R)) (0) (0) (0),
      Jet4.mk (0) (0) ((1 : R)) (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hq5 : listCenter (Jet4.const ∘ μ) (listMul (listV Jet4.eps) [
      Jet4.mk (-(μ 2)) ((-2 : R) * (μ 3)) (μ 2 ^ 2 + -(μ 4)) (0) (0),
      Jet4.mk (0) (-(μ 2)) (0) (0) (0),
      Jet4.mk ((1 : R)) (0) (-(μ 2)) (0) (0),
      Jet4.mk (0) ((2 : R)) (0) (0) (0),
      Jet4.mk (0) (0) ((1 : R)) (0) (0)
    ]) = [
      Jet4.mk (-(μ 2)) ((-3 : R) * (μ 3)) ((2 : R) * (μ 2 ^ 2) + (-3 : R) * (μ 4)) (μ 2 * μ 3 + -(μ 5)) (0),
      Jet4.mk (0) ((-2 : R) * (μ 2)) ((-2 : R) * (μ 3)) (μ 2 ^ 2 + -(μ 4)) (0),
      Jet4.mk ((1 : R)) (0) ((-2 : R) * (μ 2)) (0) (0),
      Jet4.mk (0) ((3 : R)) (0) (-(μ 2)) (0),
      Jet4.mk (0) (0) ((3 : R)) (0) (0),
      Jet4.mk (0) (0) (0) ((1 : R)) (0)
    ] := by
    dsimp [listMul, listAdd, listScale, listV, listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const, Jet4.eps]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hq6 : listCenter (Jet4.const ∘ μ) (listMul (listV Jet4.eps) [
      Jet4.mk (-(μ 2)) ((-3 : R) * (μ 3)) ((2 : R) * (μ 2 ^ 2) + (-3 : R) * (μ 4)) (μ 2 * μ 3 + -(μ 5)) (0),
      Jet4.mk (0) ((-2 : R) * (μ 2)) ((-2 : R) * (μ 3)) (μ 2 ^ 2 + -(μ 4)) (0),
      Jet4.mk ((1 : R)) (0) ((-2 : R) * (μ 2)) (0) (0),
      Jet4.mk (0) ((3 : R)) (0) (-(μ 2)) (0),
      Jet4.mk (0) (0) ((3 : R)) (0) (0),
      Jet4.mk (0) (0) (0) ((1 : R)) (0)
    ]) = [
      Jet4.mk (-(μ 2)) ((-4 : R) * (μ 3)) ((4 : R) * (μ 2 ^ 2) + (-6 : R) * (μ 4)) ((5 : R) * (μ 2 * μ 3) + (-4 : R) * (μ 5)) ((2 : R) * (μ 2 * μ 4) + -(μ 2 ^ 3) + -(μ 6)),
      Jet4.mk (0) ((-3 : R) * (μ 2)) ((-5 : R) * (μ 3)) ((3 : R) * (μ 2 ^ 2) + (-4 : R) * (μ 4)) (μ 2 * μ 3 + -(μ 5)),
      Jet4.mk ((1 : R)) (0) ((-4 : R) * (μ 2)) ((-2 : R) * (μ 3)) (μ 2 ^ 2 + -(μ 4)),
      Jet4.mk (0) ((4 : R)) (0) ((-3 : R) * (μ 2)) (0),
      Jet4.mk (0) (0) ((6 : R)) (0) (-(μ 2)),
      Jet4.mk (0) (0) (0) ((4 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((1 : R))
    ] := by
    dsimp [listMul, listAdd, listScale, listV, listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const, Jet4.eps]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hl7 : listProbe (Jet4.const ∘ μ) Jet4.eps (Shape.link (Shape.fan [1]) (Shape.fan [1, 2]) 2) = [
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (-(μ 2)) ((-4 : R) * (μ 3)) ((4 : R) * (μ 2 ^ 2) + (-6 : R) * (μ 4)) ((5 : R) * (μ 2 * μ 3) + (-4 : R) * (μ 5)) ((2 : R) * (μ 2 * μ 4) + -(μ 2 ^ 3) + -(μ 6)),
      Jet4.mk (0) ((-4 : R) * (μ 2)) ((-9 : R) * (μ 3)) ((7 : R) * (μ 2 ^ 2) + (-10 : R) * (μ 4)) ((6 : R) * (μ 2 * μ 3) + (-5 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-7 : R) * (μ 2)) ((-7 : R) * (μ 3)) ((4 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet4.mk (0) ((5 : R)) (0) ((-7 : R) * (μ 2)) ((-2 : R) * (μ 3)),
      Jet4.mk (0) (0) ((10 : R)) (0) ((-4 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((10 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((5 : R)),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    rw [listProbe_link, hf1, hf3, hc4]
    dsimp only [listCoil]
    rw [hq5]
    rw [hq6]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hc8 : listCenter (Jet4.const ∘ μ) [
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (-(μ 2)) ((-4 : R) * (μ 3)) ((4 : R) * (μ 2 ^ 2) + (-6 : R) * (μ 4)) ((5 : R) * (μ 2 * μ 3) + (-4 : R) * (μ 5)) ((2 : R) * (μ 2 * μ 4) + -(μ 2 ^ 3) + -(μ 6)),
      Jet4.mk (0) ((-4 : R) * (μ 2)) ((-9 : R) * (μ 3)) ((7 : R) * (μ 2 ^ 2) + (-10 : R) * (μ 4)) ((6 : R) * (μ 2 * μ 3) + (-5 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-7 : R) * (μ 2)) ((-7 : R) * (μ 3)) ((4 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet4.mk (0) ((5 : R)) (0) ((-7 : R) * (μ 2)) ((-2 : R) * (μ 3)),
      Jet4.mk (0) (0) ((10 : R)) (0) ((-4 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((10 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((5 : R)),
      Jet4.mk (0) (0) (0) (0) (0)
    ] = [
      Jet4.mk (-(μ 3)) ((4 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)) ((16 : R) * (μ 2 * μ 3) + (-10 : R) * (μ 5)) ((17 : R) * (μ 2 * μ 4) + (-7 : R) * (μ 2 ^ 3) + (7 : R) * (μ 3 ^ 2) + (-10 : R) * (μ 6)) ((9 : R) * (μ 2 * μ 5) + (-10 : R) * (μ 2 ^ 2 * μ 3) + (7 : R) * (μ 3 * μ 4) + (-5 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-4 : R) * (μ 3)) ((4 : R) * (μ 2 ^ 2) + (-6 : R) * (μ 4)) ((5 : R) * (μ 2 * μ 3) + (-4 : R) * (μ 5)) ((2 : R) * (μ 2 * μ 4) + -(μ 2 ^ 3) + -(μ 6)),
      Jet4.mk (0) ((-4 : R) * (μ 2)) ((-9 : R) * (μ 3)) ((7 : R) * (μ 2 ^ 2) + (-10 : R) * (μ 4)) ((6 : R) * (μ 2 * μ 3) + (-5 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-7 : R) * (μ 2)) ((-7 : R) * (μ 3)) ((4 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet4.mk (0) ((5 : R)) (0) ((-7 : R) * (μ 2)) ((-2 : R) * (μ 3)),
      Jet4.mk (0) (0) ((10 : R)) (0) ((-4 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((10 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((5 : R)),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hq9 : listCenter (Jet4.const ∘ μ) (listMul (listV Jet4.eps) [
      Jet4.mk (-(μ 3)) ((4 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)) ((16 : R) * (μ 2 * μ 3) + (-10 : R) * (μ 5)) ((17 : R) * (μ 2 * μ 4) + (-7 : R) * (μ 2 ^ 3) + (7 : R) * (μ 3 ^ 2) + (-10 : R) * (μ 6)) ((9 : R) * (μ 2 * μ 5) + (-10 : R) * (μ 2 ^ 2 * μ 3) + (7 : R) * (μ 3 * μ 4) + (-5 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-4 : R) * (μ 3)) ((4 : R) * (μ 2 ^ 2) + (-6 : R) * (μ 4)) ((5 : R) * (μ 2 * μ 3) + (-4 : R) * (μ 5)) ((2 : R) * (μ 2 * μ 4) + -(μ 2 ^ 3) + -(μ 6)),
      Jet4.mk (0) ((-4 : R) * (μ 2)) ((-9 : R) * (μ 3)) ((7 : R) * (μ 2 ^ 2) + (-10 : R) * (μ 4)) ((6 : R) * (μ 2 * μ 3) + (-5 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-7 : R) * (μ 2)) ((-7 : R) * (μ 3)) ((4 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet4.mk (0) ((5 : R)) (0) ((-7 : R) * (μ 2)) ((-2 : R) * (μ 3)),
      Jet4.mk (0) (0) ((10 : R)) (0) ((-4 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((10 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((5 : R)),
      Jet4.mk (0) (0) (0) (0) (0)
    ]) = [
      Jet4.mk (-(μ 3)) ((5 : R) * (μ 2 ^ 2) + (-6 : R) * (μ 4)) ((24 : R) * (μ 2 * μ 3) + (-15 : R) * (μ 5)) ((30 : R) * (μ 2 * μ 4) + (-11 : R) * (μ 2 ^ 3) + (16 : R) * (μ 3 ^ 2) + (-20 : R) * (μ 6)) ((20 : R) * (μ 2 * μ 5) + (-22 : R) * (μ 2 ^ 2 * μ 3) + (24 : R) * (μ 3 * μ 4) + (-15 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-5 : R) * (μ 3)) ((8 : R) * (μ 2 ^ 2) + (-11 : R) * (μ 4)) ((21 : R) * (μ 2 * μ 3) + (-14 : R) * (μ 5)) ((19 : R) * (μ 2 * μ 4) + (-8 : R) * (μ 2 ^ 3) + (7 : R) * (μ 3 ^ 2) + (-11 : R) * (μ 6)),
      Jet4.mk (0) ((-5 : R) * (μ 2)) ((-13 : R) * (μ 3)) ((11 : R) * (μ 2 ^ 2) + (-16 : R) * (μ 4)) ((11 : R) * (μ 2 * μ 3) + (-9 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-11 : R) * (μ 2)) ((-16 : R) * (μ 3)) ((11 : R) * (μ 2 ^ 2) + (-15 : R) * (μ 4)),
      Jet4.mk (0) ((6 : R)) (0) ((-14 : R) * (μ 2)) ((-9 : R) * (μ 3)),
      Jet4.mk (0) (0) ((15 : R)) (0) ((-11 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((20 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((15 : R)),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    dsimp [listMul, listAdd, listScale, listV, listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const, Jet4.eps]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hl10 : listProbe (Jet4.const ∘ μ) Jet4.eps (Shape.link (Shape.fan [2]) (Shape.link (Shape.fan [1]) (Shape.fan [1, 2]) 2) 1) = [
      Jet4.mk (0) (μ 2 * μ 3) ((6 : R) * (μ 2 * μ 4) + (-5 : R) * (μ 2 ^ 3)) ((15 : R) * (μ 2 * μ 5) + (-24 : R) * (μ 2 ^ 2 * μ 3)) ((-16 : R) * (μ 2 * μ 3 ^ 2) + (20 : R) * (μ 2 * μ 6) + (-30 : R) * (μ 2 ^ 2 * μ 4) + (11 : R) * (μ 2 ^ 4)),
      Jet4.mk (-(μ 3)) ((6 : R) * (μ 2 ^ 2) + (-6 : R) * (μ 4)) ((30 : R) * (μ 2 * μ 3) + (-15 : R) * (μ 5)) ((47 : R) * (μ 2 * μ 4) + (-24 : R) * (μ 2 ^ 3) + (16 : R) * (μ 3 ^ 2) + (-20 : R) * (μ 6)) ((49 : R) * (μ 2 * μ 5) + (-67 : R) * (μ 2 ^ 2 * μ 3) + (24 : R) * (μ 3 * μ 4) + (-15 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-7 : R) * (μ 3)) ((24 : R) * (μ 2 ^ 2) + (-23 : R) * (μ 4)) ((87 : R) * (μ 2 * μ 3) + (-44 : R) * (μ 5)) ((106 : R) * (μ 2 * μ 4) + (-49 : R) * (μ 2 ^ 3) + (39 : R) * (μ 3 ^ 2) + (-51 : R) * (μ 6)),
      Jet4.mk (0) ((-8 : R) * (μ 2)) ((-24 : R) * (μ 3)) ((48 : R) * (μ 2 ^ 2) + (-44 : R) * (μ 4)) ((106 : R) * (μ 2 * μ 3) + (-52 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-29 : R) * (μ 2)) ((-47 : R) * (μ 3)) ((66 : R) * (μ 2 ^ 2) + (-58 : R) * (μ 4)),
      Jet4.mk (0) ((8 : R)) (0) ((-62 : R) * (μ 2)) ((-54 : R) * (μ 3)),
      Jet4.mk (0) (0) ((28 : R)) (0) ((-85 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((56 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((70 : R)),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    rw [listProbe_link, hf2, hl7, hc8]
    dsimp only [listCoil]
    rw [hq9]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hc11 : listCenter (Jet4.const ∘ μ) [
      Jet4.mk (0) (μ 2 * μ 3) ((6 : R) * (μ 2 * μ 4) + (-5 : R) * (μ 2 ^ 3)) ((15 : R) * (μ 2 * μ 5) + (-24 : R) * (μ 2 ^ 2 * μ 3)) ((-16 : R) * (μ 2 * μ 3 ^ 2) + (20 : R) * (μ 2 * μ 6) + (-30 : R) * (μ 2 ^ 2 * μ 4) + (11 : R) * (μ 2 ^ 4)),
      Jet4.mk (-(μ 3)) ((6 : R) * (μ 2 ^ 2) + (-6 : R) * (μ 4)) ((30 : R) * (μ 2 * μ 3) + (-15 : R) * (μ 5)) ((47 : R) * (μ 2 * μ 4) + (-24 : R) * (μ 2 ^ 3) + (16 : R) * (μ 3 ^ 2) + (-20 : R) * (μ 6)) ((49 : R) * (μ 2 * μ 5) + (-67 : R) * (μ 2 ^ 2 * μ 3) + (24 : R) * (μ 3 * μ 4) + (-15 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-7 : R) * (μ 3)) ((24 : R) * (μ 2 ^ 2) + (-23 : R) * (μ 4)) ((87 : R) * (μ 2 * μ 3) + (-44 : R) * (μ 5)) ((106 : R) * (μ 2 * μ 4) + (-49 : R) * (μ 2 ^ 3) + (39 : R) * (μ 3 ^ 2) + (-51 : R) * (μ 6)),
      Jet4.mk (0) ((-8 : R) * (μ 2)) ((-24 : R) * (μ 3)) ((48 : R) * (μ 2 ^ 2) + (-44 : R) * (μ 4)) ((106 : R) * (μ 2 * μ 3) + (-52 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-29 : R) * (μ 2)) ((-47 : R) * (μ 3)) ((66 : R) * (μ 2 ^ 2) + (-58 : R) * (μ 4)),
      Jet4.mk (0) ((8 : R)) (0) ((-62 : R) * (μ 2)) ((-54 : R) * (μ 3)),
      Jet4.mk (0) (0) ((28 : R)) (0) ((-85 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((56 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((70 : R)),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0)
    ] = [
      Jet4.mk (μ 2 ^ 2 + -(μ 4)) ((15 : R) * (μ 2 * μ 3) + (-8 : R) * (μ 5)) ((52 : R) * (μ 2 * μ 4) + (-24 : R) * (μ 2 ^ 3) + (24 : R) * (μ 3 ^ 2) + (-28 : R) * (μ 6)) ((106 : R) * (μ 2 * μ 5) + (-135 : R) * (μ 2 ^ 2 * μ 3) + (91 : R) * (μ 3 * μ 4) + (-56 : R) * (μ 7)) ((-145 : R) * (μ 2 * μ 3 ^ 2) + (136 : R) * (μ 2 * μ 6) + (-172 : R) * (μ 2 ^ 2 * μ 4) + (49 : R) * (μ 2 ^ 4) + (106 : R) * (μ 3 * μ 5) + (58 : R) * (μ 4 ^ 2) + (-70 : R) * (μ 8)),
      Jet4.mk (-(μ 3)) ((6 : R) * (μ 2 ^ 2) + (-6 : R) * (μ 4)) ((30 : R) * (μ 2 * μ 3) + (-15 : R) * (μ 5)) ((47 : R) * (μ 2 * μ 4) + (-24 : R) * (μ 2 ^ 3) + (16 : R) * (μ 3 ^ 2) + (-20 : R) * (μ 6)) ((49 : R) * (μ 2 * μ 5) + (-67 : R) * (μ 2 ^ 2 * μ 3) + (24 : R) * (μ 3 * μ 4) + (-15 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-7 : R) * (μ 3)) ((24 : R) * (μ 2 ^ 2) + (-23 : R) * (μ 4)) ((87 : R) * (μ 2 * μ 3) + (-44 : R) * (μ 5)) ((106 : R) * (μ 2 * μ 4) + (-49 : R) * (μ 2 ^ 3) + (39 : R) * (μ 3 ^ 2) + (-51 : R) * (μ 6)),
      Jet4.mk (0) ((-8 : R) * (μ 2)) ((-24 : R) * (μ 3)) ((48 : R) * (μ 2 ^ 2) + (-44 : R) * (μ 4)) ((106 : R) * (μ 2 * μ 3) + (-52 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-29 : R) * (μ 2)) ((-47 : R) * (μ 3)) ((66 : R) * (μ 2 ^ 2) + (-58 : R) * (μ 4)),
      Jet4.mk (0) ((8 : R)) (0) ((-62 : R) * (μ 2)) ((-54 : R) * (μ 3)),
      Jet4.mk (0) (0) ((28 : R)) (0) ((-85 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((56 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((70 : R)),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hq12 : listCenter (Jet4.const ∘ μ) (listMul (listV Jet4.eps) [
      Jet4.mk (μ 2 ^ 2 + -(μ 4)) ((15 : R) * (μ 2 * μ 3) + (-8 : R) * (μ 5)) ((52 : R) * (μ 2 * μ 4) + (-24 : R) * (μ 2 ^ 3) + (24 : R) * (μ 3 ^ 2) + (-28 : R) * (μ 6)) ((106 : R) * (μ 2 * μ 5) + (-135 : R) * (μ 2 ^ 2 * μ 3) + (91 : R) * (μ 3 * μ 4) + (-56 : R) * (μ 7)) ((-145 : R) * (μ 2 * μ 3 ^ 2) + (136 : R) * (μ 2 * μ 6) + (-172 : R) * (μ 2 ^ 2 * μ 4) + (49 : R) * (μ 2 ^ 4) + (106 : R) * (μ 3 * μ 5) + (58 : R) * (μ 4 ^ 2) + (-70 : R) * (μ 8)),
      Jet4.mk (-(μ 3)) ((6 : R) * (μ 2 ^ 2) + (-6 : R) * (μ 4)) ((30 : R) * (μ 2 * μ 3) + (-15 : R) * (μ 5)) ((47 : R) * (μ 2 * μ 4) + (-24 : R) * (μ 2 ^ 3) + (16 : R) * (μ 3 ^ 2) + (-20 : R) * (μ 6)) ((49 : R) * (μ 2 * μ 5) + (-67 : R) * (μ 2 ^ 2 * μ 3) + (24 : R) * (μ 3 * μ 4) + (-15 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-7 : R) * (μ 3)) ((24 : R) * (μ 2 ^ 2) + (-23 : R) * (μ 4)) ((87 : R) * (μ 2 * μ 3) + (-44 : R) * (μ 5)) ((106 : R) * (μ 2 * μ 4) + (-49 : R) * (μ 2 ^ 3) + (39 : R) * (μ 3 ^ 2) + (-51 : R) * (μ 6)),
      Jet4.mk (0) ((-8 : R) * (μ 2)) ((-24 : R) * (μ 3)) ((48 : R) * (μ 2 ^ 2) + (-44 : R) * (μ 4)) ((106 : R) * (μ 2 * μ 3) + (-52 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-29 : R) * (μ 2)) ((-47 : R) * (μ 3)) ((66 : R) * (μ 2 ^ 2) + (-58 : R) * (μ 4)),
      Jet4.mk (0) ((8 : R)) (0) ((-62 : R) * (μ 2)) ((-54 : R) * (μ 3)),
      Jet4.mk (0) (0) ((28 : R)) (0) ((-85 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((56 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((70 : R)),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0)
    ]) = [
      Jet4.mk (μ 2 ^ 2 + -(μ 4)) ((17 : R) * (μ 2 * μ 3) + (-9 : R) * (μ 5)) ((66 : R) * (μ 2 * μ 4) + (-30 : R) * (μ 2 ^ 3) + (31 : R) * (μ 3 ^ 2) + (-36 : R) * (μ 6)) ((150 : R) * (μ 2 * μ 5) + (-189 : R) * (μ 2 ^ 2 * μ 3) + (138 : R) * (μ 3 * μ 4) + (-84 : R) * (μ 7)) ((-248 : R) * (μ 2 * μ 3 ^ 2) + (218 : R) * (μ 2 * μ 6) + (-267 : R) * (μ 2 ^ 2 * μ 4) + (73 : R) * (μ 2 ^ 4) + (197 : R) * (μ 3 * μ 5) + (102 : R) * (μ 4 ^ 2) + (-126 : R) * (μ 8)),
      Jet4.mk (-(μ 3)) ((7 : R) * (μ 2 ^ 2) + (-7 : R) * (μ 4)) ((45 : R) * (μ 2 * μ 3) + (-23 : R) * (μ 5)) ((99 : R) * (μ 2 * μ 4) + (-48 : R) * (μ 2 ^ 3) + (40 : R) * (μ 3 ^ 2) + (-48 : R) * (μ 6)) ((155 : R) * (μ 2 * μ 5) + (-202 : R) * (μ 2 ^ 2 * μ 3) + (115 : R) * (μ 3 * μ 4) + (-71 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-8 : R) * (μ 3)) ((30 : R) * (μ 2 ^ 2) + (-29 : R) * (μ 4)) ((117 : R) * (μ 2 * μ 3) + (-59 : R) * (μ 5)) ((153 : R) * (μ 2 * μ 4) + (-73 : R) * (μ 2 ^ 3) + (55 : R) * (μ 3 ^ 2) + (-71 : R) * (μ 6)),
      Jet4.mk (0) ((-9 : R) * (μ 2)) ((-31 : R) * (μ 3)) ((72 : R) * (μ 2 ^ 2) + (-67 : R) * (μ 4)) ((193 : R) * (μ 2 * μ 3) + (-96 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-37 : R) * (μ 2)) ((-71 : R) * (μ 3)) ((114 : R) * (μ 2 ^ 2) + (-102 : R) * (μ 4)),
      Jet4.mk (0) ((9 : R)) (0) ((-91 : R) * (μ 2)) ((-101 : R) * (μ 3)),
      Jet4.mk (0) (0) ((36 : R)) (0) ((-147 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((84 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((126 : R)),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    dsimp [listMul, listAdd, listScale, listV, listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const, Jet4.eps]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hq13 : listCenter (Jet4.const ∘ μ) (listMul (listV Jet4.eps) [
      Jet4.mk (μ 2 ^ 2 + -(μ 4)) ((17 : R) * (μ 2 * μ 3) + (-9 : R) * (μ 5)) ((66 : R) * (μ 2 * μ 4) + (-30 : R) * (μ 2 ^ 3) + (31 : R) * (μ 3 ^ 2) + (-36 : R) * (μ 6)) ((150 : R) * (μ 2 * μ 5) + (-189 : R) * (μ 2 ^ 2 * μ 3) + (138 : R) * (μ 3 * μ 4) + (-84 : R) * (μ 7)) ((-248 : R) * (μ 2 * μ 3 ^ 2) + (218 : R) * (μ 2 * μ 6) + (-267 : R) * (μ 2 ^ 2 * μ 4) + (73 : R) * (μ 2 ^ 4) + (197 : R) * (μ 3 * μ 5) + (102 : R) * (μ 4 ^ 2) + (-126 : R) * (μ 8)),
      Jet4.mk (-(μ 3)) ((7 : R) * (μ 2 ^ 2) + (-7 : R) * (μ 4)) ((45 : R) * (μ 2 * μ 3) + (-23 : R) * (μ 5)) ((99 : R) * (μ 2 * μ 4) + (-48 : R) * (μ 2 ^ 3) + (40 : R) * (μ 3 ^ 2) + (-48 : R) * (μ 6)) ((155 : R) * (μ 2 * μ 5) + (-202 : R) * (μ 2 ^ 2 * μ 3) + (115 : R) * (μ 3 * μ 4) + (-71 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-8 : R) * (μ 3)) ((30 : R) * (μ 2 ^ 2) + (-29 : R) * (μ 4)) ((117 : R) * (μ 2 * μ 3) + (-59 : R) * (μ 5)) ((153 : R) * (μ 2 * μ 4) + (-73 : R) * (μ 2 ^ 3) + (55 : R) * (μ 3 ^ 2) + (-71 : R) * (μ 6)),
      Jet4.mk (0) ((-9 : R) * (μ 2)) ((-31 : R) * (μ 3)) ((72 : R) * (μ 2 ^ 2) + (-67 : R) * (μ 4)) ((193 : R) * (μ 2 * μ 3) + (-96 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-37 : R) * (μ 2)) ((-71 : R) * (μ 3)) ((114 : R) * (μ 2 ^ 2) + (-102 : R) * (μ 4)),
      Jet4.mk (0) ((9 : R)) (0) ((-91 : R) * (μ 2)) ((-101 : R) * (μ 3)),
      Jet4.mk (0) (0) ((36 : R)) (0) ((-147 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((84 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((126 : R)),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0)
    ]) = [
      Jet4.mk (μ 2 ^ 2 + -(μ 4)) ((19 : R) * (μ 2 * μ 3) + (-10 : R) * (μ 5)) ((82 : R) * (μ 2 * μ 4) + (-37 : R) * (μ 2 ^ 3) + (39 : R) * (μ 3 ^ 2) + (-45 : R) * (μ 6)) ((210 : R) * (μ 2 * μ 5) + (-264 : R) * (μ 2 ^ 2 * μ 3) + (198 : R) * (μ 3 * μ 4) + (-120 : R) * (μ 7)) ((-405 : R) * (μ 2 * μ 3 ^ 2) + (357 : R) * (μ 2 * μ 6) + (-438 : R) * (μ 2 ^ 2 * μ 4) + (121 : R) * (μ 2 ^ 4) + (327 : R) * (μ 3 * μ 5) + (169 : R) * (μ 4 ^ 2) + (-210 : R) * (μ 8)),
      Jet4.mk (-(μ 3)) ((8 : R) * (μ 2 ^ 2) + (-8 : R) * (μ 4)) ((62 : R) * (μ 2 * μ 3) + (-32 : R) * (μ 5)) ((165 : R) * (μ 2 * μ 4) + (-78 : R) * (μ 2 ^ 3) + (71 : R) * (μ 3 ^ 2) + (-84 : R) * (μ 6)) ((305 : R) * (μ 2 * μ 5) + (-391 : R) * (μ 2 ^ 2 * μ 3) + (253 : R) * (μ 3 * μ 4) + (-155 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-9 : R) * (μ 3)) ((37 : R) * (μ 2 ^ 2) + (-36 : R) * (μ 4)) ((162 : R) * (μ 2 * μ 3) + (-82 : R) * (μ 5)) ((252 : R) * (μ 2 * μ 4) + (-121 : R) * (μ 2 ^ 3) + (95 : R) * (μ 3 ^ 2) + (-119 : R) * (μ 6)),
      Jet4.mk (0) ((-10 : R) * (μ 2)) ((-39 : R) * (μ 3)) ((102 : R) * (μ 2 ^ 2) + (-96 : R) * (μ 4)) ((310 : R) * (μ 2 * μ 3) + (-155 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-46 : R) * (μ 2)) ((-102 : R) * (μ 3)) ((186 : R) * (μ 2 ^ 2) + (-169 : R) * (μ 4)),
      Jet4.mk (0) ((10 : R)) (0) ((-128 : R) * (μ 2)) ((-172 : R) * (μ 3)),
      Jet4.mk (0) (0) ((45 : R)) (0) ((-238 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((120 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((210 : R)),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    dsimp [listMul, listAdd, listScale, listV, listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const, Jet4.eps]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hl14 : listProbe (Jet4.const ∘ μ) Jet4.eps (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [2]) (Shape.link (Shape.fan [1]) (Shape.fan [1, 2]) 2) 1) 2) = [
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (μ 2 ^ 2 + -(μ 4)) ((19 : R) * (μ 2 * μ 3) + (-10 : R) * (μ 5)) ((82 : R) * (μ 2 * μ 4) + (-37 : R) * (μ 2 ^ 3) + (39 : R) * (μ 3 ^ 2) + (-45 : R) * (μ 6)) ((210 : R) * (μ 2 * μ 5) + (-264 : R) * (μ 2 ^ 2 * μ 3) + (198 : R) * (μ 3 * μ 4) + (-120 : R) * (μ 7)) ((-405 : R) * (μ 2 * μ 3 ^ 2) + (357 : R) * (μ 2 * μ 6) + (-438 : R) * (μ 2 ^ 2 * μ 4) + (121 : R) * (μ 2 ^ 4) + (327 : R) * (μ 3 * μ 5) + (169 : R) * (μ 4 ^ 2) + (-210 : R) * (μ 8)),
      Jet4.mk (-(μ 3)) ((9 : R) * (μ 2 ^ 2) + (-9 : R) * (μ 4)) ((81 : R) * (μ 2 * μ 3) + (-42 : R) * (μ 5)) ((247 : R) * (μ 2 * μ 4) + (-115 : R) * (μ 2 ^ 3) + (110 : R) * (μ 3 ^ 2) + (-129 : R) * (μ 6)) ((515 : R) * (μ 2 * μ 5) + (-655 : R) * (μ 2 ^ 2 * μ 3) + (451 : R) * (μ 3 * μ 4) + (-275 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-10 : R) * (μ 3)) ((45 : R) * (μ 2 ^ 2) + (-44 : R) * (μ 4)) ((224 : R) * (μ 2 * μ 3) + (-114 : R) * (μ 5)) ((417 : R) * (μ 2 * μ 4) + (-199 : R) * (μ 2 ^ 3) + (166 : R) * (μ 3 ^ 2) + (-203 : R) * (μ 6)),
      Jet4.mk (0) ((-11 : R) * (μ 2)) ((-48 : R) * (μ 3)) ((139 : R) * (μ 2 ^ 2) + (-132 : R) * (μ 4)) ((472 : R) * (μ 2 * μ 3) + (-237 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-56 : R) * (μ 2)) ((-141 : R) * (μ 3)) ((288 : R) * (μ 2 ^ 2) + (-265 : R) * (μ 4)),
      Jet4.mk (0) ((11 : R)) (0) ((-174 : R) * (μ 2)) ((-274 : R) * (μ 3)),
      Jet4.mk (0) (0) ((55 : R)) (0) ((-366 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((165 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((330 : R)),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    rw [listProbe_link, hf1, hl10, hc11]
    dsimp only [listCoil]
    rw [hq12]
    rw [hq13]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hc15 : listCenter (Jet4.const ∘ μ) [
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (-(μ 2)) (0) (0) (0),
      Jet4.mk ((1 : R)) (0) (-(μ 2)) (0) (0),
      Jet4.mk (0) ((2 : R)) (0) (0) (0),
      Jet4.mk (0) (0) ((1 : R)) (0) (0)
    ] = [
      Jet4.mk (-(μ 2)) ((-2 : R) * (μ 3)) (μ 2 ^ 2 + -(μ 4)) (0) (0),
      Jet4.mk (0) (-(μ 2)) (0) (0) (0),
      Jet4.mk ((1 : R)) (0) (-(μ 2)) (0) (0),
      Jet4.mk (0) ((2 : R)) (0) (0) (0),
      Jet4.mk (0) (0) ((1 : R)) (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hq16 : listCenter (Jet4.const ∘ μ) (listMul (listV Jet4.eps) [
      Jet4.mk (-(μ 2)) ((-2 : R) * (μ 3)) (μ 2 ^ 2 + -(μ 4)) (0) (0),
      Jet4.mk (0) (-(μ 2)) (0) (0) (0),
      Jet4.mk ((1 : R)) (0) (-(μ 2)) (0) (0),
      Jet4.mk (0) ((2 : R)) (0) (0) (0),
      Jet4.mk (0) (0) ((1 : R)) (0) (0)
    ]) = [
      Jet4.mk (-(μ 2)) ((-3 : R) * (μ 3)) ((2 : R) * (μ 2 ^ 2) + (-3 : R) * (μ 4)) (μ 2 * μ 3 + -(μ 5)) (0),
      Jet4.mk (0) ((-2 : R) * (μ 2)) ((-2 : R) * (μ 3)) (μ 2 ^ 2 + -(μ 4)) (0),
      Jet4.mk ((1 : R)) (0) ((-2 : R) * (μ 2)) (0) (0),
      Jet4.mk (0) ((3 : R)) (0) (-(μ 2)) (0),
      Jet4.mk (0) (0) ((3 : R)) (0) (0),
      Jet4.mk (0) (0) (0) ((1 : R)) (0)
    ] := by
    dsimp [listMul, listAdd, listScale, listV, listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const, Jet4.eps]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hl17 : listProbe (Jet4.const ∘ μ) Jet4.eps (Shape.link (Shape.fan [2]) (Shape.fan [1, 2]) 1) = [
      Jet4.mk (0) (μ 2 ^ 2) ((3 : R) * (μ 2 * μ 3)) ((3 : R) * (μ 2 * μ 4) + (-2 : R) * (μ 2 ^ 3)) (μ 2 * μ 5 + -(μ 2 ^ 2 * μ 3)),
      Jet4.mk (-(μ 2)) ((-3 : R) * (μ 3)) ((5 : R) * (μ 2 ^ 2) + (-3 : R) * (μ 4)) ((6 : R) * (μ 2 * μ 3) + -(μ 5)) ((4 : R) * (μ 2 * μ 4) + (-3 : R) * (μ 2 ^ 3)),
      Jet4.mk (0) ((-5 : R) * (μ 2)) ((-8 : R) * (μ 3)) ((9 : R) * (μ 2 ^ 2) + (-7 : R) * (μ 4)) ((4 : R) * (μ 2 * μ 3) + (-2 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-11 : R) * (μ 2)) ((-7 : R) * (μ 3)) ((7 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet4.mk (0) ((5 : R)) (0) ((-13 : R) * (μ 2)) ((-2 : R) * (μ 3)),
      Jet4.mk (0) (0) ((10 : R)) (0) ((-8 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((10 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((5 : R)),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    rw [listProbe_link, hf2, hf3, hc15]
    dsimp only [listCoil]
    rw [hq16]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hc18 : listCenter (Jet4.const ∘ μ) [
      Jet4.mk (0) (μ 2 ^ 2) ((3 : R) * (μ 2 * μ 3)) ((3 : R) * (μ 2 * μ 4) + (-2 : R) * (μ 2 ^ 3)) (μ 2 * μ 5 + -(μ 2 ^ 2 * μ 3)),
      Jet4.mk (-(μ 2)) ((-3 : R) * (μ 3)) ((5 : R) * (μ 2 ^ 2) + (-3 : R) * (μ 4)) ((6 : R) * (μ 2 * μ 3) + -(μ 5)) ((4 : R) * (μ 2 * μ 4) + (-3 : R) * (μ 2 ^ 3)),
      Jet4.mk (0) ((-5 : R) * (μ 2)) ((-8 : R) * (μ 3)) ((9 : R) * (μ 2 ^ 2) + (-7 : R) * (μ 4)) ((4 : R) * (μ 2 * μ 3) + (-2 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-11 : R) * (μ 2)) ((-7 : R) * (μ 3)) ((7 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet4.mk (0) ((5 : R)) (0) ((-13 : R) * (μ 2)) ((-2 : R) * (μ 3)),
      Jet4.mk (0) (0) ((10 : R)) (0) ((-8 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((10 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((5 : R)),
      Jet4.mk (0) (0) (0) (0) (0)
    ] = [
      Jet4.mk (-(μ 3)) ((5 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)) ((19 : R) * (μ 2 * μ 3) + (-10 : R) * (μ 5)) ((20 : R) * (μ 2 * μ 4) + (-9 : R) * (μ 2 ^ 3) + (7 : R) * (μ 3 ^ 2) + (-10 : R) * (μ 6)) ((10 : R) * (μ 2 * μ 5) + (-11 : R) * (μ 2 ^ 2 * μ 3) + (7 : R) * (μ 3 * μ 4) + (-5 : R) * (μ 7)),
      Jet4.mk (-(μ 2)) ((-3 : R) * (μ 3)) ((5 : R) * (μ 2 ^ 2) + (-3 : R) * (μ 4)) ((6 : R) * (μ 2 * μ 3) + -(μ 5)) ((4 : R) * (μ 2 * μ 4) + (-3 : R) * (μ 2 ^ 3)),
      Jet4.mk (0) ((-5 : R) * (μ 2)) ((-8 : R) * (μ 3)) ((9 : R) * (μ 2 ^ 2) + (-7 : R) * (μ 4)) ((4 : R) * (μ 2 * μ 3) + (-2 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-11 : R) * (μ 2)) ((-7 : R) * (μ 3)) ((7 : R) * (μ 2 ^ 2) + (-5 : R) * (μ 4)),
      Jet4.mk (0) ((5 : R)) (0) ((-13 : R) * (μ 2)) ((-2 : R) * (μ 3)),
      Jet4.mk (0) (0) ((10 : R)) (0) ((-8 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((10 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((5 : R)),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    dsimp [listCenter, listMom, listMomAux, Function.comp_apply, Jet4.const]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  have hl19 : listProbe (Jet4.const ∘ μ) Jet4.eps (Shape.link (Shape.link (Shape.fan [1]) (Shape.link (Shape.fan [2]) (Shape.link (Shape.fan [1]) (Shape.fan [1, 2]) 2) 1) 2) (Shape.link (Shape.fan [2]) (Shape.fan [1, 2]) 1) 0) = [
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (-(μ 2 ^ 2 * μ 3) + μ 3 * μ 4) ((-19 : R) * (μ 2 * μ 3 ^ 2) + (-10 : R) * (μ 2 ^ 2 * μ 4) + (5 : R) * (μ 2 ^ 4) + (10 : R) * (μ 3 * μ 5) + (5 : R) * (μ 4 ^ 2)) ((-196 : R) * (μ 2 * μ 3 * μ 4) + (-60 : R) * (μ 2 ^ 2 * μ 5) + (151 : R) * (μ 2 ^ 3 * μ 3) + (45 : R) * (μ 3 * μ 6) + (-39 : R) * (μ 3 ^ 3) + (60 : R) * (μ 4 * μ 5)) ((-590 : R) * (μ 2 * μ 3 * μ 5) + (-430 : R) * (μ 2 * μ 4 ^ 2) + (827 : R) * (μ 2 ^ 2 * μ 3 ^ 2) + (-235 : R) * (μ 2 ^ 2 * μ 6) + (624 : R) * (μ 2 ^ 3 * μ 4) + (-194 : R) * (μ 2 ^ 5) + (120 : R) * (μ 3 * μ 7) + (-400 : R) * (μ 3 ^ 2 * μ 4) + (235 : R) * (μ 4 * μ 6) + (100 : R) * (μ 5 ^ 2)) ((-1402 : R) * (μ 2 * μ 3 * μ 6) + (1279 : R) * (μ 2 * μ 3 ^ 3) + (-2080 : R) * (μ 2 * μ 4 * μ 5) + (4704 : R) * (μ 2 ^ 2 * μ 3 * μ 4) + (-605 : R) * (μ 2 ^ 2 * μ 7) + (1520 : R) * (μ 2 ^ 3 * μ 5) + (-2326 : R) * (μ 2 ^ 4 * μ 3) + (-1166 : R) * (μ 3 * μ 4 ^ 2) + (210 : R) * (μ 3 * μ 8) + (-787 : R) * (μ 3 ^ 2 * μ 5) + (605 : R) * (μ 4 * μ 7) + (550 : R) * (μ 5 * μ 6)),
      Jet4.mk (μ 2 * μ 4 + -(μ 2 ^ 3) + μ 3 ^ 2) ((10 : R) * (μ 2 * μ 5) + (-36 : R) * (μ 2 ^ 2 * μ 3) + (17 : R) * (μ 3 * μ 4)) ((-196 : R) * (μ 2 * μ 3 ^ 2) + (45 : R) * (μ 2 * μ 6) + (-180 : R) * (μ 2 ^ 2 * μ 4) + (87 : R) * (μ 2 ^ 4) + (82 : R) * (μ 3 * μ 5) + (48 : R) * (μ 4 ^ 2)) ((-1350 : R) * (μ 2 * μ 3 * μ 4) + (120 : R) * (μ 2 * μ 7) + (-561 : R) * (μ 2 ^ 2 * μ 5) + (1176 : R) * (μ 2 ^ 3 * μ 3) + (274 : R) * (μ 3 * μ 6) + (-234 : R) * (μ 3 ^ 3) + (331 : R) * (μ 4 * μ 5)) ((-3169 : R) * (μ 2 * μ 3 * μ 5) + (-1834 : R) * (μ 2 * μ 4 ^ 2) + (210 : R) * (μ 2 * μ 8) + (4324 : R) * (μ 2 ^ 2 * μ 3 ^ 2) + (-1317 : R) * (μ 2 ^ 2 * μ 6) + (3037 : R) * (μ 2 ^ 3 * μ 4) + (-965 : R) * (μ 2 ^ 5) + (640 : R) * (μ 3 * μ 7) + (-1782 : R) * (μ 3 ^ 2 * μ 4) + (870 : R) * (μ 4 * μ 6) + (430 : R) * (μ 5 ^ 2)),
      Jet4.mk ((2 : R) * (μ 2 * μ 3)) ((19 : R) * (μ 2 * μ 4) + (-19 : R) * (μ 2 ^ 3) + (13 : R) * (μ 3 ^ 2)) ((102 : R) * (μ 2 * μ 5) + (-330 : R) * (μ 2 ^ 2 * μ 3) + (132 : R) * (μ 3 * μ 4)) ((-1127 : R) * (μ 2 * μ 3 ^ 2) + (364 : R) * (μ 2 * μ 6) + (-1210 : R) * (μ 2 ^ 2 * μ 4) + (588 : R) * (μ 2 ^ 4) + (421 : R) * (μ 3 * μ 5) + (254 : R) * (μ 4 ^ 2)) ((-5856 : R) * (μ 2 * μ 3 * μ 4) + (880 : R) * (μ 2 * μ 7) + (-2906 : R) * (μ 2 ^ 2 * μ 5) + (5528 : R) * (μ 2 ^ 3 * μ 3) + (1050 : R) * (μ 3 * μ 6) + (-878 : R) * (μ 3 ^ 3) + (1217 : R) * (μ 4 * μ 5)),
      Jet4.mk ((2 : R) * (μ 2 ^ 2) + -(μ 4)) ((48 : R) * (μ 2 * μ 3) + (-10 : R) * (μ 5)) ((240 : R) * (μ 2 * μ 4) + (-198 : R) * (μ 2 ^ 3) + (125 : R) * (μ 3 ^ 2) + (-45 : R) * (μ 6)) ((755 : R) * (μ 2 * μ 5) + (-1969 : R) * (μ 2 ^ 2 * μ 3) + (818 : R) * (μ 3 * μ 4) + (-120 : R) * (μ 7)) ((-4528 : R) * (μ 2 * μ 3 ^ 2) + (1810 : R) * (μ 2 * μ 6) + (-5082 : R) * (μ 2 ^ 2 * μ 4) + (2412 : R) * (μ 2 ^ 4) + (1804 : R) * (μ 3 * μ 5) + (1029 : R) * (μ 4 ^ 2) + (-210 : R) * (μ 8)),
      Jet4.mk ((-2 : R) * (μ 3)) ((35 : R) * (μ 2 ^ 2) + (-19 : R) * (μ 4)) ((401 : R) * (μ 2 * μ 3) + (-102 : R) * (μ 5)) ((1461 : R) * (μ 2 * μ 4) + (-1129 : R) * (μ 2 ^ 3) + (684 : R) * (μ 3 ^ 2) + (-364 : R) * (μ 6)) ((3547 : R) * (μ 2 * μ 5) + (-8022 : R) * (μ 2 ^ 2 * μ 3) + (3450 : R) * (μ 3 * μ 4) + (-880 : R) * (μ 7)),
      Jet4.mk ((-2 : R) * (μ 2)) ((-29 : R) * (μ 3)) ((282 : R) * (μ 2 ^ 2) + (-157 : R) * (μ 4)) ((1975 : R) * (μ 2 * μ 3) + (-535 : R) * (μ 5)) ((5350 : R) * (μ 2 * μ 4) + (-4105 : R) * (μ 2 ^ 3) + (2336 : R) * (μ 3 ^ 2) + (-1408 : R) * (μ 6)),
      Jet4.mk (0) ((-32 : R) * (μ 2)) ((-204 : R) * (μ 3)) ((1391 : R) * (μ 2 ^ 2) + (-767 : R) * (μ 4)) ((6767 : R) * (μ 2 * μ 3) + (-1890 : R) * (μ 5)),
      Jet4.mk ((1 : R)) (0) ((-242 : R) * (μ 2)) ((-916 : R) * (μ 3)) ((4737 : R) * (μ 2 ^ 2) + (-2532 : R) * (μ 4)),
      Jet4.mk (0) ((16 : R)) (0) ((-1148 : R) * (μ 2)) ((-2908 : R) * (μ 3)),
      Jet4.mk (0) (0) ((120 : R)) (0) ((-3822 : R) * (μ 2)),
      Jet4.mk (0) (0) (0) ((560 : R)) (0),
      Jet4.mk (0) (0) (0) (0) ((1820 : R)),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0),
      Jet4.mk (0) (0) (0) (0) (0)
    ] := by
    rw [listProbe_link, hl14, hl17, hc18]
    dsimp only [listCoil]
    dsimp [listMul, listAdd, listScale]
    repeat' refine congrArg₂ List.cons (Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))) ?_
    rfl
  dsimp only [syzygyHankelPath6B_24, Six.tree]
  rw [hl19]
  dsimp [listMom, listMomAux, Function.comp_apply, Jet4.const]
  exact Jet4.ext (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring)) (by (try simp only [h0, h1, zero_add, add_zero, zero_mul, mul_zero, one_mul, mul_one, sub_self, sub_zero, neg_zero, Jet4.zero_c0, Jet4.zero_c1, Jet4.zero_c2, Jet4.zero_c3, Jet4.zero_c4, Jet4.one_c0, Jet4.one_c1, Jet4.one_c2, Jet4.one_c3, Jet4.one_c4, Jet4.add_c0, Jet4.add_c1, Jet4.add_c2, Jet4.add_c3, Jet4.add_c4, Jet4.sub_c0, Jet4.sub_c1, Jet4.sub_c2, Jet4.sub_c3, Jet4.sub_c4, Jet4.neg_c0, Jet4.neg_c1, Jet4.neg_c2, Jet4.neg_c3, Jet4.neg_c4, Jet4.mul_c0, Jet4.mul_c1, Jet4.mul_c2, Jet4.mul_c3, Jet4.mul_c4]); (try ring))

/-- **Fourth-Order `[t⁴]` `4 × 4` Hankel Determinant Symmetry-Cancellation Theorem**:
Over EVERY commutative ring `R` and EVERY moment sequence `μ : ℕ → R` with `μ 0 = 1, μ 1 = 0`:
1. `[t⁰]`, `[t¹]` (`Gleam`), `[t²]`, and `[t³]` of `mom (probe ·)` ALL cancel identically to `0`;
2. `[t⁴]` cancels all lower-order terms to leave **exact `-3 * (hankelMatrix4 μ).det`**. -/
theorem syzygyHankelPath6_24_t0_t3_cancel_and_t4_hankel_det
    {R : Type*} [CommRing R] {μ : ℕ → R}
    (h0 : μ 0 = 1) (h1 : μ 1 = 0) :
    let Δ := mom (Jet4.const ∘ μ) (probe (Jet4.const ∘ μ) Jet4.eps syzygyHankelPath6A_24.tree) -
             mom (Jet4.const ∘ μ) (probe (Jet4.const ∘ μ) Jet4.eps syzygyHankelPath6B_24.tree)
    Δ.c0 = 0 ∧ Δ.c1 = 0 ∧ Δ.c2 = 0 ∧ Δ.c3 = 0 ∧
    Δ.c4 = -3 * (hankelMatrix4 μ).det := by
  dsimp only
  rw [hankelMatrix4_det_eq_hankel4 h0 h1, ← listMom_listProbe_eq_mom_probe,
    ← listMom_listProbe_eq_mom_probe,
    eval_syzygyHankelPath6A_24 h0 h1, eval_syzygyHankelPath6B_24 h0 h1]
  unfold hankel4
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp <;> ring

/-- **Complete 3-Point Blindness vs 4-Point Separation Corollary for `syzygyHankelPath6_24`**:
1. Every 3-point centered palette (`μ 0 = 1, μ 1 = 0`) fails to distinguish the pair through `[t⁴]`
   (`Δ = 0` in `Jet4 R`).
2. The balanced 4-point uniform rational palette `x = (-3, -1, 1, 3)` with weights `1/4`
   satisfies `μ 0 = 1, μ 1 = 0` and yields `Δ.c4 = -6912 ≠ 0`. -/
theorem syzygyHankelPath6_24_three_point_blind_and_four_point_separated :
    (∀ {R : Type*} [CommRing R] (w₁ w₂ w₃ x₁ x₂ x₃ : R),
      let μ : ℕ → R := fun k => w₁ * x₁ ^ k + w₂ * x₂ ^ k + w₃ * x₃ ^ k
      μ 0 = 1 → μ 1 = 0 →
      mom (Jet4.const ∘ μ) (probe (Jet4.const ∘ μ) Jet4.eps syzygyHankelPath6A_24.tree) -
      mom (Jet4.const ∘ μ) (probe (Jet4.const ∘ μ) Jet4.eps syzygyHankelPath6B_24.tree) = 0) ∧
    (let μ₄ : ℕ → ℚ := fun k =>
        (1 / 4 : ℚ) * (-3 : ℚ) ^ k + (1 / 4 : ℚ) * (-1 : ℚ) ^ k +
        (1 / 4 : ℚ) * (1 : ℚ) ^ k + (1 / 4 : ℚ) * (3 : ℚ) ^ k
     μ₄ 0 = 1 ∧ μ₄ 1 = 0 ∧
     (mom (Jet4.const ∘ μ₄) (probe (Jet4.const ∘ μ₄) Jet4.eps syzygyHankelPath6A_24.tree) -
      mom (Jet4.const ∘ μ₄) (probe (Jet4.const ∘ μ₄) Jet4.eps syzygyHankelPath6B_24.tree)).c4 =
        (-6912 : ℚ)) := by
  refine ⟨?_, ?_⟩
  · intro R _ w₁ w₂ w₃ x₁ x₂ x₃ μ h0 h1
    obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := syzygyHankelPath6_24_t0_t3_cancel_and_t4_hankel_det h0 h1
    ext
    · exact hc0
    · exact hc1
    · exact hc2
    · exact hc3
    · rw [hc4, hankelMatrix4_three_point_zero, mul_zero]; rfl
  · let μ₄ : ℕ → ℚ := fun k =>
      (1 / 4 : ℚ) * (-3 : ℚ) ^ k + (1 / 4 : ℚ) * (-1 : ℚ) ^ k +
      (1 / 4 : ℚ) * (1 : ℚ) ^ k + (1 / 4 : ℚ) * (3 : ℚ) ^ k
    have h0 : μ₄ 0 = 1 := by dsimp [μ₄]; norm_num
    have h1 : μ₄ 1 = 0 := by dsimp [μ₄]; norm_num
    refine ⟨h0, h1, ?_⟩
    obtain ⟨_, _, _, _, hc4⟩ :=
      syzygyHankelPath6_24_t0_t3_cancel_and_t4_hankel_det (μ := μ₄) h0 h1
    rw [hc4]
    dsimp [μ₄]
    rw [hankelMatrix4_four_point_vandermonde]
    norm_num

end SyzygyHierarchy

end Xinghan.ChromaticTreesHigherOrderHankel
end
