import Origin
import Criterion

open Fourth Filter Topology
noncomputable section
namespace Fifth
open Origin

def generate (T : Site → Site) (s : Plan) (d : List Site → ℝ) : ℕ → List Site → ℝ
  | 0, xs => d xs
  | n+1, xs => s.p n * generate T s d n (xs.map (fun x => s.m n • x + T x)) +
      (1-s.p n) * generate T s d n (xs.map (fun x => s.m n • x - T x))

def Works (T : Site → Site) (s : Plan) : Prop :=
  ∀ d : List Site → ℝ, Admissible d →
  (∀ᶠ n in atTop, 0 < generate T s d n reference) ∧
  ∀ xs, Tendsto (fun n => generate T s d n xs / generate T s d n reference)
      atTop (𝓝 (hullHalfPerim (xs.map embed)))

def reversePlan (s : Plan) : Plan where
  m := s.m
  p j := 1-s.p j
  lo j := sub_nonneg.mpr (s.hi j)
  hi j := sub_le_self _ (s.lo j)

theorem reverse_energy (s : Plan) : Diverges (reversePlan s) ↔ Diverges s := by
  have e : energy (reversePlan s) = energy s := by
    funext j
    simp [reversePlan,energy,mul_comm]
  simp only [Diverges,e]

theorem reversed (T : Site → Site) (s : Plan) :
    Works (fun x => -T x) s ↔ Works T (reversePlan s) := by
  have e (d : List Site → ℝ) (n : ℕ) (xs : List Site) :
      generate (fun x => -T x) s d n xs = generate T (reversePlan s) d n xs := by
    induction n generalizing xs with
    | zero => rfl
    | succ n ih =>
      simp only [generate,ih,sub_neg_eq_add,← sub_eq_add_neg]
      simp [reversePlan,add_comm]
  simp only [Works,e]

theorem true_turn (s : Plan) : Works turn s ↔ Diverges s := by
  have e (d : List Site → ℝ) (n : ℕ) (xs : List Site) :
      generate turn s d n xs = bill s d n xs := by
    induction n generalizing xs with
    | zero => rfl
    | succ n ih => simp only [generate,bill,ih]; rfl
  simp only [Works,e]
  exact criterion s

def sumCoord (x : Site) : ℝ := x.1 + (x.2:ℝ)
def diffCoord (x : Site) : ℝ := x.1 - (x.2:ℝ)

theorem plain_form (s : Plan) (n : ℕ) :
    ∃ a b : ℝ, ∀ x : Site, generate swap s diagSeed n [x,0] =
      a*|sumCoord x| + b*|diffCoord x| := by
  induction n with
  | zero =>
    refine ⟨1,1,fun x => ?_⟩
    simp [generate,diag_pair,diagCost,sumCoord,diffCoord]
  | succ n ih =>
    obtain ⟨a,b,h⟩ := ih
    let m : ℕ := s.m n
    let p := s.p n
    refine ⟨a*(p*|(m:ℝ)+1|+(1-p)*|(m:ℝ)-1|),b*(p*|(m:ℝ)-1|+(1-p)*|(m:ℝ)+1|),fun x => ?_⟩
    have us : sumCoord (m • x + swap x) = ((m:ℝ)+1)*sumCoord x := by
      simp [sumCoord,swap,nsmul_eq_mul]; ring
    have ud : diffCoord (m • x + swap x) = ((m:ℝ)-1)*diffCoord x := by
      simp [diffCoord,swap,nsmul_eq_mul]; ring
    have vs : sumCoord (m • x - swap x) = ((m:ℝ)-1)*sumCoord x := by
      simp [sumCoord,swap,nsmul_eq_mul]; ring
    have vd : diffCoord (m • x - swap x) = ((m:ℝ)+1)*diffCoord x := by
      simp [diffCoord,swap,nsmul_eq_mul]; ring
    have h0 : swap 0 = 0 := rfl
    simp only [generate,List.map_cons,List.map_nil,h0,smul_zero,add_zero,sub_zero,h]
    rw [us,ud,vs,vd,abs_mul,abs_mul,abs_mul,abs_mul]
    unfold m p
    ring

theorem plain_impossible (s : Plan) : ¬ Works swap s := by
  intro h
  obtain ⟨pos,lim⟩ := h diagSeed diag_admissible
  have pair (x : Site) : Tendsto
      (fun n => generate swap s diagSeed n [x,0] / generate swap s diagSeed n reference)
      atTop (𝓝 ‖embed x‖) := by
    simpa only [List.map_cons,List.map_nil,emb0,half_pair,dist_zero_right] using lim [x,0]
  have e : ‖embed (1,1)‖ + ‖embed (1,-1)‖ = 2 := by
    refine tendsto_nhds_unique ((pair (1,1)).add (pair (1,-1))) ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [pos] with n hn
    rw [← add_div,eq_div_iff hn.ne']
    obtain ⟨a,b,ha⟩ := plain_form s n
    norm_num [reference,ha,sumCoord,diffCoord]
    ring
  have h1 : 1 < ‖embed (1,1)‖ := by
    have he : ‖embed (1,1)‖ ^ 2 = 2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]; norm_num [embed]
    nlinarith [norm_nonneg (embed (1,1))]
  have h2 : 1 < ‖embed (1,-1)‖ := by
    have he : ‖embed (1,-1)‖ ^ 2 = 2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]; norm_num [embed]
    nlinarith [norm_nonneg (embed (1,-1))]
  linarith

theorem axis_schedule {T : Site →+ Site} (h : Cross T) (s : Plan) :
    Works T s ↔ ((∀ x, T x = turn x) ∨ (∀ x, T x = -turn x)) ∧ Diverges s := by
  constructor
  · intro ht
    rcases cross_cases h with t|t|t|t
    · exact ⟨Or.inl t, (true_turn s).mp ((funext t : (T : Site → Site) = turn) ▸ ht)⟩
    · rw [show (T : Site → Site) = fun x => -turn x from funext t, reversed,
        true_turn,reverse_energy] at ht
      exact ⟨Or.inr t,ht⟩
    · exact (plain_impossible s ((funext t : (T : Site → Site) = swap) ▸ ht)).elim
    · rw [show (T : Site → Site) = fun x => -swap x from funext t,reversed] at ht
      exact (plain_impossible _ ht).elim
  · rintro ⟨t|t,hs⟩
    · rw [show (T : Site → Site) = turn from funext t, true_turn]
      exact hs
    · rw [show (T : Site → Site) = fun x => -turn x from funext t, reversed,
        true_turn, reverse_energy]
      exact hs

theorem synthesis (q : Site → Bool) {T : Site →+ Site} (h : Cross T) (s : Plan) :
    (FiniteRich q (paired T) ∧ Diverges s) ↔ (Independent q ∧ Works T s) := by
  rw [observable_cross q h,axis_schedule h,and_assoc]

end Fifth
