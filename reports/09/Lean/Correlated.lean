import Tax

/-!
# Fair single-round marginals can hide cancellation

A block chooses either (+, −) or (−, +) with equal weights. The block
choices are independent. The two signs inside a block are opposite.
The average below is over the complete finite histories of those choices.
-/

open Filter Topology Fourth
noncomputable section
namespace Fifth.Correlated

/-- One independent fair bit per pair of rounds. -/
def mean : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | k + 1, f => (mean k (fun bs => f (true :: bs)) +
      mean k (fun bs => f (false :: bs))) / 2

theorem mean_const {k : ℕ} {f : List Bool → ℝ} {c : ℝ}
    (h : ∀ bs, bs.length = k → f bs = c) : mean k f = c := by
  induction k generalizing f with
  | zero => exact h [] rfl
  | succ k ih =>
    rw [mean, ih (fun bs hb => h (true :: bs) (by simp [hb])),
      ih (fun bs hb => h (false :: bs) (by simp [hb]))]
    ring

/-- The first sign is the bit itself. The second sign reverses it. -/
def sign (b second : Bool) : Bool := if second then !b else b

/-- Each individual round has probability one half for each sign. -/
theorem fair_marginals (k i : ℕ) (hi : i < k) (second a : Bool) :
    mean k (fun bs => if sign (bs[i]?.getD false) second = a then 1 else 0) = 1/2 := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      rw [mean]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      have hc (c : ℝ) : mean k (fun _ => c) = c := mean_const (fun _ _ => rfl)
      rw [hc (if sign true second = a then 1 else 0),
        hc (if sign false second = a then 1 else 0)]
      cases second <;> cases a <;> norm_num [sign]
    | succ i =>
      simp only [mean, List.getElem?_cons_succ, ih i (by omega)]
      ring

theorem opposite (b : Bool) : sign b true ≠ sign b false := by
  cases b <;> decide

def move (m : ℕ) (b : Bool) := if b then plus m else minus m

def block (m : ℕ) (b : Bool) (x : Site) : Site :=
  move m (sign b true) (move m (sign b false) x)

/-- Both orders give the same scalar map for every reuse count. -/
theorem block_eq (m : ℕ) (b : Bool) (x : Site) :
    block m b x = (m^2 + 1) • x := by
  cases b <;> apply Prod.ext <;>
    simp [block, move, sign, plus, minus, turn, nsmul_eq_mul] <;> ring

def run (m : ℕ) : List Bool → Site → Site
  | [], x => x
  | b :: bs, x => run m bs (block m b x)

theorem run_eq (m : ℕ) (bs : List Bool) (x : Site) :
    run m bs x = (m^2 + 1)^bs.length • x := by
  induction bs generalizing x with
  | nil => simp [run]
  | cons b bs ih =>
    rw [run, ih, block_eq, List.length_cons, pow_succ (m^2 + 1), mul_smul]

theorem run_two (bs : List Bool) (x : Site) : run 2 bs x = (5:ℕ)^bs.length • x :=
  run_eq 2 bs x

/-- The plan obtained by recording only the one-round marginals. -/
def nominal : Plan :=
  ⟨fun _ => 2, fun _ => 1/2, fun _ => by norm_num, fun _ => by norm_num⟩

theorem nominal_energy (j : ℕ) : energy nominal j = 1/16 := by
  norm_num [energy, nominal]

theorem nominal_diverges : Diverges nominal := by
  intro hs
  have hz := hs.tendsto_atTop_zero
  have hc : Tendsto (energy nominal) atTop (𝓝 (1/16)) :=
    tendsto_const_nhds.congr' (Eventually.of_forall (fun j => (nominal_energy j).symm))
  have := tendsto_nhds_unique hz hc
  norm_num at this

/-- If the next block has only begun, average over its first sign. -/
def price (n : ℕ) (xs : List Site) : ℝ :=
  mean (n / 2) fun bs =>
    let ys := xs.map (run 2 bs)
    if n % 2 = 0 then witnessFee ys
    else (witnessFee (ys.map (plus 2)) + witnessFee (ys.map (minus 2))) / 2

private theorem tax_nsmul (a : ℕ) (z : ℂ) : tax (a • z) = (a:ℝ) * tax z := by
  simp [tax, nsmul_eq_mul, abs_mul, mul_add]

theorem even_price (k : ℕ) (x : Site) :
    price (2*k) [x,0] = 5^k * tax (embed x) := by
  rw [price, show 2*k / 2 = k by omega]
  apply mean_const
  intro bs hb
  simp only [List.map_cons, List.map_nil, run_two, hb, smul_zero, show 2*k % 2 = 0 by omega,
    ite_true, witness_pair, emb0, sub_zero, emb_nsmul, tax_nsmul, Nat.cast_pow, Nat.cast_ofNat]

theorem odd_price (k : ℕ) (x : Site) :
    price (2*k+1) [x,0] =
      5^k * ((tax (embed (plus 2 x)) + tax (embed (minus 2 x))) / 2) := by
  rw [price, show (2*k+1) / 2 = k by omega]
  apply mean_const
  intro bs hb
  simp only [List.map_cons, List.map_nil, run_two, hb, smul_zero,
    ite_eq_right (show ¬ (2*k+1) % 2 = 0 by omega), witness_pair,
    emb_plus, emb_minus, emb0, mul_zero, sub_zero, emb_nsmul,
    mul_smul_comm, tax_nsmul, Nat.cast_pow, Nat.cast_ofNat]
  ring

def diagonal : List Site := [(1,1),0]
def ratio (n : ℕ) : ℝ := price n diagonal / price n reference

theorem even_prices (k : ℕ) :
    price (2*k) diagonal = 5^k * 2 ∧ price (2*k) reference = 5^k := by
  norm_num [diagonal, reference, even_price, tax, embed]

theorem odd_prices (k : ℕ) :
    price (2*k+1) diagonal = 5^k * 4 ∧ price (2*k+1) reference = 5^k * 3 := by
  norm_num [diagonal, reference, odd_price, tax, embed, plus, minus, turn, nsmul_eq_mul]

theorem even_ratio (k : ℕ) : ratio (2*k) = 2 := by
  rw [ratio, (even_prices k).1, (even_prices k).2, mul_div_cancel_left₀ _ (by positivity)]

theorem odd_ratio (k : ℕ) : ratio (2*k+1) = 4/3 := by
  rw [ratio, (odd_prices k).1, (odd_prices k).2, mul_div_mul_left _ _ (by positivity)]

theorem reference_pos (n : ℕ) : 0 < price n reference := by
  rcases show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega with h | h
  · rw [h, (even_prices _).2]
    positivity
  · rw [h, (odd_prices _).2]
    positivity

theorem no_limit (r : ℝ) : ¬ Tendsto ratio atTop (𝓝 r) := by
  intro h
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp h (1/3) (by norm_num)
  have h₀ := hn (2*n) (by omega)
  have h₁ := hn (2*n+1) (by omega)
  rw [even_ratio, Real.dist_eq, abs_lt] at h₀
  rw [odd_ratio, Real.dist_eq, abs_lt] at h₁
  linarith

/-- Recording the per-round probabilities discards the dependence between
adjacent signs. Even a single fixed lattice pair detects the difference. -/
theorem counterexample :
    Diverges nominal ∧
    (∀ k i : ℕ, i < k → ∀ second a : Bool,
      mean k (fun bs => if sign (bs[i]?.getD false) second = a then 1 else 0) =
        nominal.p (2*i + second.toNat)) ∧
    Admissible witnessFee ∧ (∀ n, 0 < price n reference) ∧
    ¬ Tendsto ratio atTop (𝓝 (hullHalfPerim (diagonal.map embed))) :=
  ⟨nominal_diverges, fair_marginals, witness_ok, reference_pos, no_limit _⟩

end Fifth.Correlated
