import MarkovCore

open Filter Topology
noncomputable section
namespace Seventh

/-- All harmonics of the two base phases vanish. For unoriented geometry the
base phases are the squares of the one-step rotations. -/
def AllModes (p q : ℝ) (z w : ℂ) : Prop :=
  ∀ k : ℕ, 0 < k → Tendsto (signal p q (z^k) (w^k)) atTop (𝓝 0)

theorem swap_walk (p q : ℝ) (z w : ℂ) (n : ℕ) :
    walk q p w z n = Prod.swap (walk p q z w n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [walk,ih,update,Prod.fst_swap,Prod.snd_swap,Prod.swap_prod_mk]
    congr 1 <;> ring

theorem swap_signal (p q : ℝ) (z w : ℂ) :
    signal q p w z = signal p q z w := by
  funext n
  rw [signal,signal,swap_walk,Prod.fst_swap,Prod.snd_swap,add_comm]

theorem common_mode (p q : ℝ) (z : ℂ) (n : ℕ) : signal p q z z n = z^(n+1) := by
  have h : walk p q z z n = (z^(n+1),z^(n+1)) := by
    induction n with
    | zero => simp [walk]
    | succ n ih =>
      rw [walk,ih]
      simp only [update]
      rw [pow_succ z (n+1)]
      congr 1 <;> ring
  rw [signal,h]
  simp only
  ring

theorem no_common (p q : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ¬ Tendsto (signal p q z z) atTop (𝓝 0) := by
  intro h
  have e : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by
    simpa only [common_mode,norm_pow,hz,one_pow,norm_zero] using h.norm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds e)

theorem no_collision {p q : ℝ} {z w : ℂ} (hz : ‖z‖ = 1)
    (h : AllModes p q z w) (k : ℕ) (hk : 0 < k) : z^k ≠ w^k := by
  intro he
  have hh := h k hk
  rw [← he] at hh
  exact no_common p q (by simp [hz]) hh

theorem absorbing_equation {q : ℝ} {z w : ℂ} (hz : ‖z‖ = 1)
    (h : Tendsto (signal 1 q z w) atTop (𝓝 0)) :
    z + w * (1 - 2*(q : ℂ)) = 0 := by
  let c := z + w*(1-2*(q:ℂ))
  have hx (n : ℕ) : ‖(walk 1 q z w n).1‖ = 1 := by
    induction n with
    | zero => exact hz
    | succ n ih => simp [walk,update,hz,ih]
  have hn := h.comp (tendsto_add_atTop_nat 1)
  have he : Tendsto (fun n => c * (walk 1 q z w n).1) atTop (𝓝 0) := by
    have h' := (hn.sub (h.const_mul (w * (q:ℂ)))).const_mul (2:ℂ)
    simp only [mul_zero,sub_zero] at h'
    refine h'.congr' (Eventually.of_forall (fun n => ?_))
    simp only [Function.comp_apply,signal,walk,update,Complex.ofReal_one,c]
    ring
  have hc : Tendsto (fun _ : ℕ => ‖c‖) atTop (𝓝 0) := by
    simpa only [norm_mul,hx,mul_one,norm_zero] using he.norm
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hc)

theorem no_absorbing {q : ℝ} {z w : ℂ} (hz : ‖z‖ = 1) :
    ¬ AllModes 1 q z w := by
  intro h
  have h₁ := absorbing_equation (by simp [hz]) (h 1 one_pos)
  have h₂ := absorbing_equation (by simp [hz]) (h 2 (by decide))
  simp only [pow_one] at h₁
  have hn : z ≠ 0 := by intro he; simp [he] at hz
  have hh : z*(z-w) = 0 := by linear_combination h₂ - w * h₁
  exact no_collision hz h 1 one_pos (by simpa using sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hn))

theorem alternating_pair (z w : ℂ) (n : ℕ) :
    walk 0 0 z w (2*n+1) = ((z*w)^(n+1),(z*w)^(n+1)) := by
  induction n with
  | zero => simp [walk,update,mul_comm]
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+1+1 by omega,walk,walk,ih,pow_succ (z*w) (n+1)]
    simp only [update,Complex.ofReal_zero]
    congr 1 <;> ring

theorem no_alternation {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ¬ Tendsto (signal 0 0 z w) atTop (𝓝 0) := by
  intro h
  have hd : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n+1; omega) tendsto_id
  have hn (n : ℕ) : signal 0 0 z w (2*n+1) = (z*w)^(n+1) := by
    rw [signal,alternating_pair]
    simp only
    ring
  have hh : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,hn,norm_pow,norm_mul,hz,hw,one_mul,one_pow,norm_zero]
      using (h.comp hd).norm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hh)

theorem boundary {p q : ℝ} {z w : ℂ} (hp : 0 ≤ p) (hP : p ≤ 1)
    (hq : 0 ≤ q) (hQ : q ≤ 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : AllModes p q z w) : p < 1 ∧ q < 1 ∧ 0 < p+q := by
  refine ⟨hP.lt_of_ne ?_,hQ.lt_of_ne ?_,?_⟩
  · rintro rfl
    exact no_absorbing hz h
  · rintro rfl
    apply no_absorbing (q := p) (w := z) hw
    intro k hk
    rw [swap_signal]
    exact h k hk
  · by_contra! he
    have ep : p = 0 := by linarith
    have eq : q = 0 := by linarith
    have ha := h 1 one_pos
    rw [ep,eq,pow_one,pow_one] at ha
    exact no_alternation hz hw ha

end Seventh
