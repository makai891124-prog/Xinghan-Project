import Schedule
import Integer
import Calibration

open scoped ComplexConjugate
open Filter Topology Fourth
noncomputable section
namespace Fifth

def bill (s : Plan) (d : List Site → ℝ) : ℕ → List Site → ℝ
  | 0, l => d l
  | n+1, l => s.p n * bill s d n (l.map (plus (s.m n))) +
      (1-s.p n) * bill s d n (l.map (minus (s.m n)))

def Calibrates (s : Plan) (d : List Site → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < bill s d n reference) ∧
  ∀ xs : List Site, Tendsto (fun n => bill s d n xs / bill s d n reference)
    atTop (𝓝 (hullHalfPerim (xs.map embed)))

def Universal (s : Plan) : Prop := ∀ d : List Site → ℝ, Admissible d → Calibrates s d

def lifted (s : Plan) (d : List ℂ → ℝ) : ℕ → List ℂ → ℝ
  | 0, xs => d xs
  | n+1, xs => s.p n * lifted s d n (xs.map (step (s.m n) * ·)) +
      (1-s.p n) * lifted s d n (xs.map (conj (step (s.m n)) * ·))

def expansion (s : Plan) : ℕ → ℝ
  | 0 => 1
  | n+1 => expansion s n * ‖step (s.m n)‖

theorem expansion_pos (s : Plan) (n : ℕ) : 0 < expansion s n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => exact mul_pos ih (norm_pos_iff.mpr (step_ne _))

theorem energy_nn (s : Plan) (j : ℕ) : 0 ≤ energy s j := by
  unfold energy
  split
  · exact div_nonneg (mul_nonneg (s.lo j) (sub_nonneg.mpr (s.hi j))) (sq_nonneg _)
  · exact le_rfl

theorem expansion_bound (s : Plan) (n : ℕ) :
    1 + ∑ j ∈ Finset.range n, energy s j ≤ expansion s n := by
  induction n with
  | zero => simp [expansion]
  | succ n ih =>
    have hn := Finset.sum_nonneg (s := Finset.range n) (fun j _ => energy_nn s j)
    have h1 : 1 ≤ ‖step (s.m n)‖ := by nlinarith [step_sq (s.m n),norm_nonneg (step (s.m n))]
    have he : energy s n ≤ ‖step (s.m n)‖ - 1 := by
      unfold energy
      split
      · next hm =>
        have h2 : (2:ℝ) ≤ s.m n := by exact_mod_cast hm
        have hl : 2 ≤ ‖step (s.m n)‖ := by nlinarith [step_sq (s.m n)]
        apply le_trans _ (show (1:ℝ) ≤ _ by linarith)
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (s.p n - 1/2)]
      · linarith
    rw [expansion,Finset.sum_range_succ]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1)
      (show 0 ≤ expansion s n - 1 by linarith)]

theorem expands {s : Plan} (h : Diverges s) : Tendsto (expansion s) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hu : ∃ n, b ≤ ∑ j ∈ Finset.range n, energy s j := by
    by_contra! hh
    exact h (summable_of_sum_range_le (energy_nn s) (fun n => (hh n).le))
  obtain ⟨n,hn⟩ := hu
  filter_upwards [eventually_ge_atTop n] with k hk
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    (fun j _ _ => energy_nn s j)
  linarith [expansion_bound s k]

theorem lifted_fee (s : Plan) {d : List ℂ → ℝ} (h : IsFee d) (n : ℕ) :
    IsFee (lifted s d n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact .add (.scale _ (s.lo n) (ih.pull (step (s.m n) * ·)))
      (.scale _ (sub_nonneg.mpr (s.hi n)) (ih.pull (conj (step (s.m n)) * ·)))

theorem bill_eq (s : Plan) {d : List Site → ℝ} (n : ℕ) (xs : List Site) :
    bill s d n xs = lifted s (rounded (liftFee d)) n (xs.map embed) := by
  induction n generalizing xs with
  | zero =>
    have hh : readSite ∘ snap ∘ embed = id := by
      funext x
      simp [(emb_grd x).fix,read_emb]
    simp only [bill,lifted,rounded,liftFee,List.map_map,hh,List.map_id]
  | succ n ih =>
    have hp : embed ∘ plus (s.m n) = (step (s.m n) * ·) ∘ embed := funext (emb_plus _)
    have hn : embed ∘ minus (s.m n) = (conj (step (s.m n)) * ·) ∘ embed := funext (emb_minus _)
    simp only [bill,lifted,ih,List.map_map,hp,hn]

theorem dir_spec (m : ℕ) : (‖step m‖:ℂ) * (dir m:ℂ) = step m := polar _ _
theorem dir_inv_spec (m : ℕ) : (‖step m‖:ℂ) * (↑((dir m)⁻¹) : ℂ) = conj (step m) := by
  simpa only [Circle.coe_inv_eq_conj, map_mul, Complex.conj_ofReal]
    using congrArg (conj : ℂ → ℂ) (dir_spec m)

theorem mapped_pos (m : ℕ) (x y : ℂ) (r : ℝ) (w : Circle)
    (hw : x-y = (r:ℂ)*(w:ℂ)) :
    step m*x - step m*y = ((‖step m‖*r:ℝ):ℂ) * (↑(w*dir m) : ℂ) := by
  rw [← mul_sub,hw,Circle.coe_mul,Complex.ofReal_mul]
  nth_rw 1 [← dir_spec m]
  ring

theorem mapped_neg (m : ℕ) (x y : ℂ) (r : ℝ) (w : Circle)
    (hw : x-y = (r:ℂ)*(w:ℂ)) :
    conj (step m)*x - conj (step m)*y = ((‖step m‖*r:ℝ):ℂ) * (↑(w*(dir m)⁻¹) : ℂ) := by
  rw [← mul_sub,hw,Circle.coe_mul,Complex.ofReal_mul,← dir_inv_spec]
  ring

theorem mixture_bound {p ε a b c e : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (h1 : |a-b| ≤ ε) (h2 : |c-e| ≤ ε) :
    |(p*a+(1-p)*c) - (p*b+(1-p)*e)| ≤ ε := by
  rw [abs_le] at *
  constructor <;> linarith [mul_le_mul_of_nonneg_left h1.1 hp,
    mul_le_mul_of_nonneg_left h1.2 hp, mul_le_mul_of_nonneg_left h2.1 (sub_nonneg.mpr hq),
    mul_le_mul_of_nonneg_left h2.2 (sub_nonneg.mpr hq)]

end Fifth
