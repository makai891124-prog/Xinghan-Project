import RiskUndo
import TypicalTrial

/-! Archive optimization uses a disjoint sum of actual endpoint quotients
indexed by retained raw words. No symmetry of the retained set is required. -/
open Fourth Sixth.Response Seventh.Path Seventh.Turn Eighth.Reserve
open Ninth.Typical hiding count plus
open Filter Topology
noncomputable section
namespace Ninth.Risk

def charge (U V : Op) (p : ℝ) {n : ℕ} (w : Word n) : ℝ :=
  (count (routed U V p n w.1 w.2) : ℝ)

def archiveFee (U V : Op) (p : ℝ) {n : ℕ} (s : Finset (Word n)) : ℝ :=
  ∑ a ∈ s, charge U V p a

abbrev Kept (U V : Op) (p : ℝ) {n : ℕ} (s : Finset (Word n)) :=
  (w : {x // x ∈ s}) × (Site ⧸ (routed U V p n w.val.1 w.val.2).range)

variable {U V : Op} {p δ : ℝ} {n : ℕ}

theorem charge_pos (hu : 0 < count U) (hv : 0 < count V) (p : ℝ) (w : Word n) :
    0 < charge U V p w := by
  have h (m : ℕ) (b : Bool) (u : Tail m) : 0 < count (routed U V p m b u) := by
    induction m generalizing b with
    | zero => simp [routed,Library.count_unit]
    | succ m ih =>
      rw [routed,count_comp]
      exact Nat.mul_pos (ih _ _) (by unfold act; split <;> assumption)
  exact Nat.cast_pos.mpr (h n _ _)

theorem kept_card (hu : 0 < count U) (hv : 0 < count V) (p : ℝ) (s : Finset (Word n)) :
    (Nat.card (Kept U V p s) : ℝ) = archiveFee U V p s := by
  classical
  let F (w : {x // x ∈ s}) : Fintype (Site ⧸ (routed U V p n w.val.1 w.val.2).range) := by
    have h : 0 < count (routed U V p n w.val.1 w.val.2) :=
      Nat.cast_pos.mp (charge_pos hu hv p w.val)
    let : Finite (Site ⧸ (routed U V p n w.val.1 w.val.2).range) :=
      Nat.finite_of_card_ne_zero h.ne'
    exact Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum,archiveFee,
    ← Finset.sum_attach s (charge U V p)]
  have ef (w : {x // x ∈ s}) :
      Fintype.card (Site ⧸ (routed U V p n w.val.1 w.val.2).range) =
      count (routed U V p n w.val.1 w.val.2) := (Nat.card_eq_fintype_card).symm
  simp only [ef]
  rfl

def entropy (r : ℝ) := -(r*Real.log r + (1-r)*Real.log (1-r))
def centerRate (A B r : ℝ) := entropy r + r*Real.log A + (1-r)*Real.log B
def contrast (A B r : ℝ) := (Real.log A-Real.log r) - (Real.log B-Real.log (1-r))

theorem err_open (hp : 0 < p) (hP : p < 1) :
    0 < err p ∧ 0 < 1-err p :=
  ⟨lt_min hp (sub_pos.mpr hP),sub_pos.mpr ((min_le_left p (1-p)).trans_lt hP)⟩

private theorem one_fee (hu : 0 < count U) (hv : 0 < count V)
    (hp : 0 < p) (hP : p < 1) (b c : Bool) :
    (count (act U V (useX p b c)) : ℝ) = transition p p b c *
      Real.exp (centerRate (count U) (count V) (err p) +
        contrast (count U) (count V) (err p) * noise p b c) := by
  obtain ⟨h₁,h₂⟩ := err_open hp hP
  have hU : 0 < (count U : ℝ) := by exact_mod_cast hu
  have hV : 0 < (count V : ℝ) := by exact_mod_cast hv
  have e : transition p p b c = if useX p b c then err p else 1-err p := by
    by_cases h : 1-p ≤ p
    · cases b <;> cases c <;> simp [transition,useX,guess,h,err]
    · cases b <;> cases c <;> simp [transition,useX,guess,h,err,min_eq_left (le_of_not_ge h)]
  rw [e,noise]
  cases h : useX p b c
  · simp only [act,Bool.false_eq_true,ite_false]
    rw [show centerRate (count U) (count V) (err p) +
        contrast (count U) (count V) (err p) * (0-err p) =
        Real.log (count V:ℝ)-Real.log (1-err p) by
          unfold centerRate contrast entropy;ring,
        Real.exp_sub,Real.exp_log hV,Real.exp_log h₂,mul_div_cancel₀ _ h₂.ne']
  · simp only [act,ite_true]
    rw [show centerRate (count U) (count V) (err p) +
        contrast (count U) (count V) (err p) * (1-err p) =
        Real.log (count U:ℝ)-Real.log (err p) by
          unfold centerRate contrast entropy;ring,
        Real.exp_sub,Real.exp_log hU,Real.exp_log h₁,mul_div_cancel₀ _ h₁.ne']

theorem path_identity (hu : 0 < count U) (hv : 0 < count V)
    (hp : 0 < p) (hP : p < 1) (w : Word n) :
    charge U V p w = fullWeight p p n w * (2*
      Real.exp (centerRate (count U) (count V) (err p)*n +
        contrast (count U) (count V) (err p) * residual p n w.1 w.2)) := by
  let c := centerRate (count U) (count V) (err p)
  let d := contrast (count U) (count V) (err p)
  have h (m : ℕ) (b : Bool) (u : Tail m) :
      (count (routed U V p m b u):ℝ) = weight p p m b u *
        Real.exp (c*m+d*residual p m b u) := by
    induction m generalizing b with
    | zero => simp [routed,Library.count_unit,weight,Typical.residual,ones]
    | succ m ih =>
      rw [routed,count_comp,Nat.cast_mul,ih,one_fee hu hv hp hP,weight,residual_add,
        Nat.cast_add,Nat.cast_one]
      rw [show c*((m:ℝ)+1)+d*(noise p b (u 0)+residual p m (u 0) (Fin.tail u)) =
         (c*(m:ℝ)+d*residual p m (u 0) (Fin.tail u)) + (c+d*noise p b (u 0)) by ring,
         Real.exp_add (c*(m:ℝ)+d*residual p m (u 0) (Fin.tail u)) (c+d*noise p b (u 0))]
      unfold c d
      ring
  rw [charge,h,fullWeight]
  unfold c d
  ring

theorem archive_exists (U V : Op) (p : ℝ) (hd : 0 ≤ δ) (m : ℕ) :
    ∃ t : Finset (Word (m+1)), 1-δ ≤ mass p t ∧
      ∀ s : Finset (Word (m+1)), 1-δ ≤ mass p s → archiveFee U V p t ≤ archiveFee U V p s := by
  let A := (Finset.univ : Finset (Finset (Word (m+1)))).filter (fun t => 1-δ ≤ mass p t)
  have hn : A.Nonempty :=
    ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [total_mass]; linarith⟩⟩
  obtain ⟨t,ht,e⟩ := A.exists_min_image (archiveFee U V p) hn
  exact ⟨t,(Finset.mem_filter.mp ht).2,fun s hs => e s
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)⟩

def retained (U V : Op) (p δ : ℝ) (m : ℕ) := if hd : 0 ≤ δ then
  (archive_exists U V p hd m).choose else (∅ : Finset (Word (m+1)))

def archiveOpt (U V : Op) (p δ : ℝ) (m : ℕ) := archiveFee U V p (retained U V p δ m)

theorem archive_spec (U V : Op) (p : ℝ) (hd : 0 ≤ δ) (m : ℕ) :
    1-δ ≤ mass p (retained U V p δ m) ∧
    ∀ s : Finset (Word (m+1)), 1-δ ≤ mass p s → archiveOpt U V p δ m ≤ archiveFee U V p s := by
  rw [archiveOpt,retained,dite_eq_left hd]
  exact (archive_exists U V p hd m).choose_spec

end Ninth.Risk

