import Integer

/-!
# Exact price balance forces an isotropic cost

Only the values of `h` on the integer lattice are constrained. The argument
does not assume a cut representation, symmetry of `h`, or strict positivity.
The intermediate radial profile agrees exactly with each original ray by
integer homogeneity. Balance makes that profile constant on a dense orbit.
-/

open scoped ComplexConjugate
open Complex
noncomputable section

namespace Fourth

private theorem axis_bound (h : ℂ → ℝ)
    (nn : ∀ z, Grid z → 0 ≤ h z)
    (hom : ∀ z, Grid z → ∀ n : ℕ, h (n • z) = n * h z)
    {z : ℂ} (hz : Grid z) (a : ℤ) :
    Grid ((a:ℂ) * z) ∧ h ((a:ℂ) * z) ≤ |(a:ℝ)| * (h z + h (-z)) := by
  have hneg : Grid (-z) := by simpa using grd0.sub hz
  have hn (x : ℂ) (hx : Grid x) (n : ℕ) :
      Grid ((n:ℂ)*x) ∧ h ((n:ℂ)*x) = n * h x := by
    simpa only [nsmul_eq_mul] using And.intro (hx.smul n) (hom x hx n)
  cases a with
  | ofNat n =>
    have ht := hn z hz n
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    rw [abs_of_nonneg (by positivity), ht.2]
    exact ⟨ht.1, mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (nn _ hneg)) (by positivity)⟩
  | negSucc n =>
    have ht := hn (-z) hneg (n+1)
    rw [Int.negSucc_eq]
    push_cast at ht ⊢
    rw [neg_mul, ← mul_neg, abs_neg, abs_of_nonneg (by positivity), ht.2]
    exact ⟨ht.1, mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (nn _ hz)) (by positivity)⟩

private theorem linear_bound (h : ℂ → ℝ)
    (nn : ∀ z, Grid z → 0 ≤ h z)
    (tri : ∀ x y, Grid x → Grid y → h (x+y) ≤ h x + h y)
    (hom : ∀ z, Grid z → ∀ n : ℕ, h (n • z) = n * h z) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, Grid z → h z ≤ C * ‖z‖ := by
  have ha := nn 1 grd1
  have hb := nn (-1) (by simpa using grd0.sub grd1)
  have hc := nn I grdI
  have hd := nn (-I) (by simpa using grd0.sub grdI)
  refine ⟨(h 1 + h (-1)) + (h I + h (-I)) + 1, by linarith, ?_⟩
  rintro z ⟨⟨a,ha'⟩,⟨b,hb'⟩⟩
  obtain ⟨h₁,h₂⟩ := axis_bound h nn hom grd1 a
  obtain ⟨h₃,h₄⟩ := axis_bound h nn hom grdI b
  have e : (a:ℂ)*1 + (b:ℂ)*I = z := by apply Complex.ext <;> simp [ha',hb']
  have ht := (tri _ _ h₁ h₃).trans (add_le_add h₂ h₄)
  rw [e, ← ha', ← hb'] at ht
  linarith [norm_nonneg z, mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z)
    (add_nonneg ha hb), mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (add_nonneg hc hd)]

private theorem exact_profile (h : ℂ → ℝ)
    (nn : ∀ z, Grid z → 0 ≤ h z)
    (tri : ∀ x y, Grid x → Grid y → h (x+y) ≤ h x + h y)
    (hom : ∀ z, Grid z → ∀ n : ℕ, h (n • z) = n * h z)
    (pos : ∃ v, Grid v ∧ 0 < h v) :
    ∃ f : Circle → ℝ, Continuous f ∧ ∀ (x : ℂ), Grid x → ∀ (r : ℝ) (w : Circle),
      0 < r → x = (r : ℂ) * (w : ℂ) → h x / r = f w := by
  obtain ⟨C,hC,bound⟩ := linear_bound h nn tri hom
  obtain ⟨g,agree,gnn,gtri,gbd⟩ := Stable.extend Grid grd0
    (fun _ _ => Grid.add) (fun _ _ => Grid.sub) h nn tri hC bound
  obtain ⟨v,hv,hpos⟩ := pos
  obtain ⟨f,hf,_,_,hlim⟩ := Stable.stable g gnn gtri ⟨C,hC,gbd⟩
    ⟨v,h v,hpos,fun n => by rw [agree _ (hv.smul n), hom v hv n]⟩
  refine ⟨f,hf,fun x hx r w hr hw => ?_⟩
  by_contra hne
  have hp := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨R,hR⟩ := hlim _ (half_pos hp)
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (R/r))
  obtain ⟨hn₀,hn'⟩ := max_lt_iff.mp hn
  have hh := hR ((n:ℝ)*r) ((div_lt_iff₀ hr).mp hn').le w
  rw [← Complex.real_smul] at hw
  rw [mul_smul, ← hw, Nat.cast_smul_eq_nsmul, agree _ (hx.smul n),
    hom x hx n, mul_div_mul_left _ _ hn₀.ne'] at hh
  exact (half_lt_self hp).not_ge hh

/-- Exact mirror balance at every lattice input plus integer homogeneity
determines every price from the first generator. -/
theorem rigidity {m : ℕ} (hm : 2 ≤ m) (h : ℂ → ℝ)
    (nn : ∀ z, Grid z → 0 ≤ h z)
    (tri : ∀ x y, Grid x → Grid y → h (x+y) ≤ h x + h y)
    (hom : ∀ z, Grid z → ∀ n : ℕ, h (n • z) = n * h z)
    (bal : ∀ z, Grid z → h (step m * z) = h (conj (step m) * z)) :
    ∀ z, Grid z → h z = h 1 * ‖z‖ := by
  by_cases hp : ∃ v, Grid v ∧ 0 < h v
  case neg =>
    have hz (z : ℂ) (hg : Grid z) : h z = 0 :=
      le_antisymm (le_of_not_gt (fun hh => hp ⟨z,hg,hh⟩)) (nn z hg)
    intro z hg
    rw [hz _ hg, hz _ grd1, zero_mul]
  obtain ⟨f,hf,hrep⟩ := exact_profile h nn tri hom hp
  have hv : step m ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (step_large hm))
  let u := unitDir (step m) hv
  let s : ℝ := ‖step m‖^2
  have hs : 0 < s := pow_pos (norm_pos_iff.mpr hv) _
  have hstep (x : ℂ) (hx : Grid x) : h ((step m)^2 * x) = s * h x := by
    rw [pow_two, mul_assoc, bal _ ((step_grid m).mul hx), ← mul_assoc, Complex.conj_mul',
      ← Complex.ofReal_pow, step_sq]
    have he := hom x hx (m^2+1)
    rw [nsmul_eq_mul] at he
    simpa [s, step_sq] using he
  have horbit (k : ℕ) :
      Grid (((step m)^2)^k) ∧ h (((step m)^2)^k) = s^k * h 1 := by
    induction k with
    | zero => simp [grd1]
    | succ k ih =>
      have hg : Grid ((step m)^2) := by rw [pow_two]; exact (step_grid m).mul (step_grid m)
      rw [pow_succ', pow_succ' s, hstep _ ih.1, ih.2, mul_assoc]
      exact ⟨hg.mul ih.1, rfl⟩
  have hd : DenseRange (fun k : ℕ => (u^2)^k) :=
    Mixing.dense_even_powers u (no_resonance hm hv)
  have hf₀ : f = fun _ => h 1 := by
    refine hd.equalizer hf continuous_const (funext fun k => ?_)
    have he : ((step m)^2)^k = ((s^k : ℝ) : ℂ) * (↑((u^2)^k) : ℂ) := by
      rw [Complex.ofReal_pow, Circle.coe_pow, ← mul_pow, Circle.coe_pow]
      unfold s
      rw [Complex.ofReal_pow, ← mul_pow, polar _ hv]
    have hh := hrep _ (horbit k).1 _ _ (pow_pos hs k) he
    rw [(horbit k).2, mul_div_cancel_left₀ _ (pow_pos hs k).ne'] at hh
    exact hh.symm
  intro z hg
  by_cases hz : z = 0
  · subst z
    simpa using hom 1 grd1 0
  have hr := norm_pos_iff.mpr hz
  have hh := hrep _ hg _ _ hr (polar _ hz).symm
  rw [hf₀] at hh
  exact (div_eq_iff hr.ne').mp hh

/-- All input rules in this version are integer operations on sites. -/
theorem integer_rigidity {m : ℕ} (hm : 2 ≤ m) (h : Site → ℝ)
    (nn : ∀ p, 0 ≤ h p)
    (tri : ∀ p q, h (p+q) ≤ h p + h q)
    (hom : ∀ p, ∀ n : ℕ, h (n • p) = n * h p)
    (bal : ∀ p, h (plus m p) = h (minus m p)) :
    ∀ p, h p = h (1,0) * ‖embed p‖ := by
  have add (p q : Site) : embed (p+q) = embed p + embed q := by
    simp [embed]; ring
  have ht : ∀ z, Grid z → h (readSite z) = h (readSite 1) * ‖z‖ := by
    apply rigidity hm (fun z => h (readSite z)) (fun z _ => nn _)
    · intro x y hx hy
      rw [← emb_read hx, ← emb_read hy, ← add, read_emb, read_emb, read_emb]
      exact tri _ _
    · intro x hx n
      rw [← emb_read hx, ← emb_nsmul, read_emb, read_emb]
      exact hom _ _
    · intro x hx
      rw [← emb_read hx, ← emb_plus, ← emb_minus, read_emb, read_emb]
      exact bal _
  intro p
  simpa only [read_emb, show readSite 1 = (1,0) by rw [← emb1, read_emb]] using
    ht (embed p) (emb_grd _)

end Fourth
