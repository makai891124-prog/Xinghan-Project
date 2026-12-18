import Integer
import First

/-! Extra assumptions behind a signed interchange, and a competing interchange. -/
noncomputable section
namespace Fourth

def swap (p : Site) : Site := (p.2,p.1)

def Cross (T : Site →+ Site) : Prop :=
  (T (1,0) = (0,1) ∨ T (1,0) = (0,-1)) ∧
  (T (0,1) = (1,0) ∨ T (0,1) = (-1,0))

theorem cross_cases {T : Site →+ Site} (h : Cross T) :
    (∀ p, T p = turn p) ∨ (∀ p, T p = -turn p) ∨
    (∀ p, T p = swap p) ∨ (∀ p, T p = -swap p) := by
  have hx (x y : ℤ) : T (x,y) = x • T (1,0) + y • T (0,1) := by
    rw [← map_zsmul, ← map_zsmul, ← map_add]
    congr 1
    simp [Prod.smul_mk]
  rcases h with ⟨a|a,b|b⟩
  · right; right; left; rintro ⟨x,y⟩; rw [hx,a,b]; simp [swap,Prod.smul_mk]
  · left; rintro ⟨x,y⟩; rw [hx,a,b]; simp [turn,Prod.smul_mk]
  · right; left; rintro ⟨x,y⟩; rw [hx,a,b]; simp [turn,Prod.smul_mk]
  · right; right; right; rintro ⟨x,y⟩; rw [hx,a,b]; simp [swap,Prod.smul_mk]

theorem reversible_cross {T : Site →+ Site} (h : Cross T) :
    Function.Injective (fun p => p + T p) ↔
      (∀ p, T p = turn p) ∨ (∀ p, T p = -turn p) := by
  constructor
  · intro hin
    rcases cross_cases h with t|t|t|t
    · exact .inl t
    · exact .inr t
    · have e : ((1,-1) : Site) = 0 := hin (by simp [t,swap,Prod.mk_add_mk])
      exact absurd e (by decide)
    · have e : ((1,1) : Site) = 0 := hin (by simp [t,swap,Prod.mk_add_mk])
      exact absurd e (by decide)
  · rintro (t|t) ⟨a,b⟩ ⟨c,d⟩ he <;>
      simp [t,turn,Prod.mk_add_mk] at he ⊢ <;> omega

theorem twice (p : Site) : turn (turn p) = -p := by cases p; simp [turn]

def shear (p : Site) : Site := (p.1+p.2,p.2)
theorem shear_breaks {T : Site →+ Site} (h : Cross T) :
    T (shear (1,0)) ≠ shear (T (1,0)) := by
  have e : shear (1,0) = (1,0) := by decide
  rw [e]
  rcases h.1 with a|a <;> rw [a] <;> decide

def plain (m : ℕ) (d : List Site → ℝ) : ℕ → List Site → ℝ
  | 0, xs => d xs
  | n+1, xs => plain m d n (xs.map fun p => m • p + swap p) +
      plain m d n (xs.map fun p => m • p - swap p)

def diagSeed (xs : List Site) : ℝ :=
  axisFee (fun z => ⌊z.re⌋ + ⌊z.im⌋) (xs.map embed) +
  axisFee (fun z => ⌊z.re⌋ - ⌊z.im⌋) (xs.map embed)

def diagCost (x : Site) : ℝ := |(x.1:ℝ)+x.2| + |(x.1:ℝ)-x.2|

theorem diag_pair (x y : Site) : diagSeed [x,y] = diagCost (x-y) := by
  simp [diagSeed,axisFee_pair,embed,diagCost]
  congr 2 <;> ring_nf

theorem diag_admissible : Admissible diagSeed := by
  refine ⟨.add ((axisFee_fee _).pull embed) ((axisFee_fee _).pull embed),?_,?_⟩
  · intro x y; rw [diag_pair, diag_pair, sub_zero]
  · refine ⟨(1,0),2,by norm_num,?_⟩
    apply Filter.Tendsto.congr' _ (tendsto_const_nhds (x := (2:ℝ)))
    filter_upwards [Filter.eventually_gt_atTop (0:ℕ)] with n hn
    simp [diag_pair,diagCost,Prod.smul_mk]
    field_simp
    ring

theorem plain_cost {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (x : Site) :
    plain m diagSeed n [x,0] = (2*(m:ℝ))^n * diagCost x := by
  induction n generalizing x with
  | zero => simp [plain, diag_pair]
  | succ n ih =>
    have h0 : swap 0 = 0 := rfl
    simp only [plain,List.map_cons,List.map_nil,h0,smul_zero,add_zero,sub_zero,ih]
    have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
    simp [diagCost,swap,nsmul_eq_mul]
    have ax (k : ℝ) (hk : 0 ≤ k) (z t : ℝ) (he : t = k*z) : |t| = k*|z| := by
      rw [he,abs_mul,abs_of_nonneg hk]
    rw [ax (m+1) (by linarith) ((x.1:ℝ) + (x.2:ℝ)) ((m:ℝ)*x.1+x.2+((m:ℝ)*x.2+x.1)) (by ring),
        ax (m-1) (by linarith) ((x.1:ℝ) - (x.2:ℝ)) ((m:ℝ)*x.1+x.2-((m:ℝ)*x.2+x.1)) (by ring),
        ax (m-1) (by linarith) ((x.1:ℝ) + (x.2:ℝ)) ((m:ℝ)*x.1-x.2+((m:ℝ)*x.2-x.1)) (by ring),
        ax (m+1) (by linarith) ((x.1:ℝ) - (x.2:ℝ)) ((m:ℝ)*x.1-x.2-((m:ℝ)*x.2-x.1)) (by ring)]
    ring

theorem plain_diagonal {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    plain m diagSeed n [(1,1),0] / plain m diagSeed n reference = 1 := by
  unfold reference
  rw [plain_cost hm, plain_cost hm]
  norm_num [diagCost]
  omega

theorem zero_even {d : List Site → ℝ} (hd : Admissible d) (k : ℕ) (x : Site) :
    tree 0 d (2*k) [x,0] = 4^k * d [x,0] := by
  induction k generalizing x with
  | zero => simp [tree]
  | succ k ih =>
    have he : d [-x,0] = d [x,0] := by
      simpa [hd.fee.sym 0 x] using (hd.inv 0 x).symm
    have ht : turn (-turn x) = x := by cases x; simp [turn]
    have h0 : turn 0 = 0 := by decide
    rw [Nat.mul_succ]
    simp only [tree,plus,minus,List.map_cons,List.map_nil,zero_smul,zero_add,zero_sub,
      h0, neg_zero,ht,twice,neg_neg,ih,he]
    ring

theorem zero_odd {d : List Site → ℝ} (hd : Admissible d) (k : ℕ) (x : Site) :
    tree 0 d (2*k+1) [x,0] = 2*4^k * d [turn x,0] := by
  have he : d [-turn x,0] = d [turn x,0] := by
    simpa [hd.fee.sym 0 (turn x)] using (hd.inv 0 (turn x)).symm
  have h0 : turn 0 = 0 := by decide
  rw [tree]
  simp only [plus,minus,List.map_cons,List.map_nil,zero_smul,zero_add,zero_sub,
    h0,neg_zero,zero_even hd,he]
  ring

end Fourth
