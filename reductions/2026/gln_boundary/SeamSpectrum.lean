import SeamTrace

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)

/-!
Change the basis once on each strand. Indices 0,1,2 represent the
integer heights -1,0,1. The centre-to-centre transition is absent.
All three step laws follow by expanding powers of a sum.
-/
open Matrix

def frame : Matrix D D K := Matrix.of fun a i => p.c a ^ (i.val+2)
def dual : Matrix D D K := Matrix.of fun i a => p.c a ^ (i.rev.val+2)

lemma dual_frame : p.dual * p.frame = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have ht := p.atom_pair j i
  have he : (if j=i then (1 : K) else 0) = (if i=j then 1 else 0) := by
    by_cases h : i=j
    · simp [h]
    · simp [h,Ne.symm h]
  refine Eq.trans (Finset.sum_congr rfl ?_) (ht.trans he)
  intro a _
  simp only [dual,frame,Matrix.of_apply,pow_add]
  calc
    _ = p.c a ^ 3 * (p.c a * p.c a ^ j.val * p.c a ^ i.rev.val) := by ring
    _ = _ := by rw [p.cube,one_mul]

lemma frame_dual : p.frame * p.dual = 1 := mul_eq_one_comm.mp p.dual_frame

def band (q : D) : Matrix D D K := Matrix.of fun i j =>
  if i.val + 1 = j.val + q.val ∧ ¬(i.val = 1 ∧ j.val = 1) then 1 else 0

def physical (q : D) : Matrix D D K := Matrix.of (p.step q)

lemma frame0 (a : D) : p.frame a 0 = p.c a ^ 2 := rfl
lemma frame1 (a : D) : p.frame a 1 = 1 := p.cube _
lemma frame2 (a : D) : p.frame a 2 = p.c a := by
  change p.c a ^ (3+1) = _
  rw [pow_succ,p.cube,one_mul]

lemma dual0 (a : D) : p.dual 0 a = p.c a := p.frame2 a
lemma dual1 (a : D) : p.dual 1 a = 1 := p.frame1 a
lemma dual2 (a : D) : p.dual 2 a = p.c a ^ 2 := rfl

lemma fourth (a b : D) : (p.c a + p.c b)^4 = p.c a + p.c b := by
  by_cases h : p.c a + p.c b = 0
  · simp [h]
  obtain ⟨u,hu⟩ := p.onto _ h
  rw [← hu,show (4:ℕ) = 3+1 from rfl,pow_succ,p.cube,one_mul]

lemma change_frame (q : D) : p.physical q = p.frame * band q * p.dual := by
  ext a b
  change (p.c a + p.c b) ^ (2+q.val) = _
  fin_cases q
  · change (p.c a + p.c b)^2 = _
    rw [add_sq,p.two]
    norm_num [Matrix.mul_apply, Fin.sum_univ_three,band,p.frame0,p.frame1,p.frame2,
      p.dual0,p.dual1,p.dual2, D]
  · change (p.c a + p.c b)^3 = _
    rw [← p.unequal_pow,unequal]
    norm_num [Matrix.mul_apply, Fin.sum_univ_three,band,p.frame0,p.frame1,p.frame2,
      p.dual0,p.dual1,p.dual2, D]
  · change (p.c a + p.c b)^4 = _
    rw [p.fourth]
    norm_num [Matrix.mul_apply, Fin.sum_univ_three,band,p.frame0,p.frame1,p.frame2,
      p.dual0,p.dual1,p.dual2, D]
    ring

def transfer : {n : ℕ} → Word n → Matrix D D K
  | 0, _ => 1
  | _+1, d => band (d 0) * transfer (drop d)

lemma transfer_push (q : D) (d : Word n) : transfer (K := K) (push q d) =
    band q * transfer d := by rw [transfer,push_zero,drop_push]

def productSteps (d : Word n) : Matrix D D K := Matrix.of (p.chain d)

lemma productSteps_eq (d : Word n) :
    p.productSteps d = p.frame * transfer d * p.dual := by
  induction n with
  | zero =>
    rw [transfer,mul_one,p.frame_dual]
    ext a b
    exact (p.chain_nil d a b).trans Matrix.one_apply.symm
  | succ n ih =>
    have he (q : D) (e : Word n) :
        p.productSteps (push q e) = p.physical q * p.productSteps e := by
      ext a b
      exact p.chain_cons e q a b
    rw [← recover d,he,p.change_frame,ih,transfer_push]
    rw [Matrix.mul_assoc _ p.dual,← Matrix.mul_assoc p.dual,← Matrix.mul_assoc p.dual,
      p.dual_frame, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc p.frame]

theorem trace_formula (d : Word n) :
    p.moment p.faceWeight d = Matrix.trace (transfer d) := by
  rw [p.closed_chain]
  change Matrix.trace (p.productSteps d) = _
  rw [p.productSteps_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc,p.dual_frame,Matrix.one_mul]

lemma integer_step (d : Word n) (i j : D) (h : transfer (K := K) d i j ≠ 0) :
    i.val + n = j.val + cost d := by
  induction n generalizing i with
  | zero =>
    rw [transfer,Matrix.one_apply] at h
    split at h
    · subst j; simp [cost]
    · exact (h rfl).elim
  | succ n ih =>
    rw [transfer,Matrix.mul_apply] at h
    obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hk' := ih _ k (right_ne_zero_of_mul hk)
    have hl := left_ne_zero_of_mul hk
    have hm : i.val + 1 = k.val + (d 0).val := by
      by_contra hn
      exact hl (by simp [band,hn])
    have he := cost_push (d 0) (drop d)
    rw [recover d] at he
    omega

theorem face_spectrum (d : Word n) (h : p.moment p.faceWeight d ≠ 0) : cost d = n := by
  rw [p.trace_formula, Matrix.trace] at h
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hw := integer_step (K := K) d i i hi
  omega

end Palette
end Xinghan.Boundary
