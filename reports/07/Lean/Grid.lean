import Angle
import Dynamics
import Stable

open scoped ComplexConjugate
open Complex Filter Topology
noncomputable section
namespace Fourth

def Grid (z : ℂ) : Prop := (∃ a : ℤ, z.re = a) ∧ (∃ b : ℤ, z.im = b)

def snap (z : ℂ) : ℂ := (⌊z.re⌋ : ℂ) + (⌊z.im⌋ : ℂ)*I

theorem snap_mem (z : ℂ) : Grid (snap z) := by
  exact ⟨⟨⌊z.re⌋, by simp [snap]⟩, ⟨⌊z.im⌋, by simp [snap]⟩⟩

theorem Grid.fix {z : ℂ} (h : Grid z) : snap z = z := by
  rcases h with ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  apply Complex.ext <;> simp [snap, ha,hb]

theorem snap_error (z : ℂ) : ‖snap z - z‖ ≤ 2 := by
  have hb (r : ℝ) : |(⌊r⌋ : ℝ) - r| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one r], by linarith [Int.floor_le r]⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simpa [snap] using (add_le_add (hb z.re) (hb z.im)).trans (show (1:ℝ)+1 ≤ 2 by norm_num)

theorem grd0 : Grid 0 := ⟨⟨0, by simp⟩,⟨0, by simp⟩⟩
theorem grd1 : Grid 1 := ⟨⟨1, by simp⟩,⟨0, by simp⟩⟩
theorem grdI : Grid I := ⟨⟨0, by simp⟩,⟨1, by simp⟩⟩

theorem Grid.add {x y : ℂ} (hx : Grid x) (hy : Grid y) : Grid (x+y) := by
  rcases hx with ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  rcases hy with ⟨⟨c,hc⟩,⟨d,hd⟩⟩
  exact ⟨⟨a+c, by simp [ha,hc]⟩,⟨b+d, by simp [hb,hd]⟩⟩

theorem Grid.sub {x y : ℂ} (hx : Grid x) (hy : Grid y) : Grid (x-y) := by
  rcases hx with ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  rcases hy with ⟨⟨c,hc⟩,⟨d,hd⟩⟩
  exact ⟨⟨a-c, by simp [ha,hc]⟩,⟨b-d, by simp [hb,hd]⟩⟩

theorem Grid.mul {x y : ℂ} (hx : Grid x) (hy : Grid y) : Grid (x*y) := by
  rcases hx with ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  rcases hy with ⟨⟨c,hc⟩,⟨d,hd⟩⟩
  exact ⟨⟨a*c-b*d, by simp [ha,hb,hc,hd]⟩,⟨a*d+b*c, by simp [ha,hb,hc,hd]⟩⟩

theorem step_grid (m : ℕ) : Grid (step m) := ⟨⟨m, by simp [step]⟩,⟨1, by simp [step]⟩⟩
theorem bar_grid (m : ℕ) : Grid (conj (step m)) :=
  ⟨⟨m, by simp [step]⟩,⟨-1, by simp [step]⟩⟩

theorem Grid.smul {x : ℂ} (hx : Grid x) (n : ℕ) : Grid (n • x) := by
  induction n with
  | zero => simpa using grd0
  | succ n ih => rw [succ_nsmul]; exact ih.add hx

structure Seed (d : List ℂ → ℝ) : Prop where
  fee : IsFee d
  inv : ∀ x y, Grid x → Grid y → d [x,y] = d [x-y,0]
  pos : ∃ v : ℂ, Grid v ∧ ∃ a : ℝ, 0 < a ∧ ∀ n : ℕ, (n:ℝ)*a ≤ d [n • v,0]

variable {d : List ℂ → ℝ}

theorem Seed.subadd (hd : Seed d) (x y : ℂ) (hx : Grid x) (hy : Grid y) :
    d [x+y,0] ≤ d [x,0] + d [y,0] := by
  have h := hd.fee.tri (x+y) y 0
  rwa [hd.inv _ _ (hx.add hy) hy, add_sub_cancel_right] at h

theorem Seed.int_bound (hd : Seed d) (x : ℂ) (hx : Grid x) (a : ℤ) :
    Grid ((a:ℂ)*x) ∧ d [(a:ℂ)*x,0] ≤ |(a:ℝ)| * d [x,0] := by
  have aux (n : ℕ) : Grid ((n:ℂ)*x) ∧ d [(n:ℂ)*x,0] ≤ (n:ℝ)*d [x,0] := by
    induction n with
    | zero => simp [grd0,hd.fee.diag]
    | succ n ih =>
      push_cast
      rw [add_mul, one_mul, add_mul, one_mul]
      exact ⟨ih.1.add hx, (hd.subadd _ _ ih.1 hx).trans (add_le_add_left ih.2 _)⟩
  cases a with
  | ofNat n => simpa using aux n
  | negSucc n =>
    have h := aux (n+1)
    have he := hd.inv 0 _ grd0 h.1
    rw [hd.fee.sym, zero_sub] at he
    have hg := grd0.sub h.1
    rw [zero_sub] at hg
    have ha : Grid (-((↑(n+1:ℕ):ℂ)*x)) ∧
        d [-((↑(n+1:ℕ):ℂ)*x),0] ≤ (↑(n+1:ℕ):ℝ)*d [x,0] := ⟨hg, he ▸ h.2⟩
    rw [Int.negSucc_eq]
    push_cast
    rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]
    simpa using ha

theorem Seed.bound (hd : Seed d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, Grid x → d [x,0] ≤ C*‖x‖ := by
  have h1 := hd.fee.nn [1,0]
  have hi := hd.fee.nn [I,0]
  refine ⟨d [1,0] + d [I,0] + 1, by linarith, ?_⟩
  rintro z ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  have hh := hd.int_bound 1 grd1 a
  have hv := hd.int_bound I grdI b
  have he : (a:ℂ)*1 + (b:ℂ)*I = z := by apply Complex.ext <;> simp [ha,hb]
  have hm := (hd.subadd _ _ hh.1 hv.1).trans (add_le_add hh.2 hv.2)
  rw [he, ← ha, ← hb] at hm
  nlinarith [Complex.abs_re_le_norm z, Complex.abs_im_le_norm z, norm_nonneg z]

def rounded (d : List ℂ → ℝ) (xs : List ℂ) := d (xs.map snap)

theorem Seed.profile (hd : Seed d) :
    ∃ f : Circle → ℝ, Continuous f ∧ (∀ z, 0 ≤ f z) ∧ (∃ z, 0 < f z) ∧
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (x y : ℂ) (r : ℝ) (w : Circle),
      R ≤ r → x - y = (r : ℂ) * (w : ℂ) → |rounded d [x,y] / r - f w| ≤ ε := by
  obtain ⟨C,hC,bound⟩ := hd.bound
  obtain ⟨g,agree,nn,tri,bd⟩ := Stable.extend Grid grd0
    (fun _ _ => Grid.add) (fun _ _ => Grid.sub) (fun z => d [z,0])
    (fun _ _ => hd.fee.nn _) hd.subadd hC bound
  obtain ⟨v,hv,a,ha,hs⟩ := hd.pos
  obtain ⟨f,hf,hn,hp,hu⟩ := Stable.stable g nn tri ⟨C,hC,bd⟩
    ⟨v,a,ha,fun n => by rw [agree _ (hv.smul n)]; exact hs n⟩
  refine ⟨f,hf,hn,hp,fun ε hε => ?_⟩
  obtain ⟨R,hR⟩ := hu (ε/2) (half_pos hε)
  refine ⟨max R (8*C/ε), fun x y r w hr hw => ?_⟩
  obtain ⟨hr1,hr2⟩ := max_le_iff.mp hr
  have hp' : 0 < r := lt_of_lt_of_le (by positivity) hr2
  have hdif : ‖snap x - snap y - (x-y)‖ ≤ 4 := by
    rw [show snap x - snap y - (x-y) = (snap x - x) - (snap y - y) by abel]
    exact (norm_sub_le _ _).trans (by linarith [snap_error x, snap_error y])
  have he : rounded d [x,y] = g (snap x - snap y) := by
    rw [agree _ ((snap_mem x).sub (snap_mem y))]
    exact hd.inv _ _ (snap_mem x) (snap_mem y)
  have hb := (Stable.variation g tri bd (snap x - snap y) (x-y)).trans
    (mul_le_mul_of_nonneg_left hdif hC.le)
  have h1 : |rounded d [x,y] / r - g (x-y) / r| ≤ ε/2 := by
    rw [he, ← sub_div, abs_div, abs_of_pos hp', div_le_iff₀ hp']
    linarith [(div_le_iff₀ hε).mp hr2]
  have h2 := hR r hr1 w
  rw [Complex.real_smul, ← hw] at h2
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans (by linarith))

end Fourth
