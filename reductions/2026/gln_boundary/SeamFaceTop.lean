import SeamSpectrum
import SeamFace
import SeamProgram

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)

open Matrix
open Classical

lemma transfer_ones (n : ℕ) : transfer (K := K) (fun _ : Fin (n+1) => 1) = band 1 := by
  induction n with
  | zero =>
    rw [transfer,transfer,mul_one]
  | succ n ih =>
    rw [transfer]
    change band 1 * transfer (fun _ : Fin (n+1) => 1) = _
    rw [ih]
    ext i j
    simp only [Matrix.mul_apply,band,Matrix.of_apply]
    rw [Fintype.sum_eq_single i]
    · by_cases he : i = j
      · subst j; split <;> simp
      · have hn : i.val ≠ j.val := fun h => he (Fin.ext h)
        simp [hn]
    intro k hk
    have hn : i.val ≠ k.val := fun h => hk (Fin.ext h.symm)
    simp [hn]

/-- A single symbolic witness for all polygon lengths. -/
theorem face_hit (n : ℕ) :
    p.moment p.faceWeight (push 0 (push 2 (fun _ : Fin (n+1) => 1))) = 1 := by
  rw [p.trace_formula,transfer_push,transfer_push,transfer_ones]
  norm_num [Matrix.trace,Matrix.mul_apply,Matrix.diag_apply,Fin.sum_univ_three,band,D]

/-- A plain polygon on the left and a programmed cap on the right. -/
def plainFace (x : Word n) : K :=
  ∑ a, if p.route (p.c a) (List.ofFn x) (p.c a) then 1 else 0

theorem bare_face_cap (n : ℕ) : (fun x : Word (n+3) =>
    p.plainFace x * p.network (program (fun _ => 2)) x) = p.faceWeight := by
  funext x
  rw [p.program_on,plainFace,faceWeight,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [walkWeight]
  split
  next h =>
    have he := p.face_balanced (show p.Face x from ⟨_,h⟩)
    simp only [balanced,ite_eq_left he,one_mul,mark,twist]
    rw [← Finset.prod_pow]
    rfl
  next => rw [zero_mul]

theorem face_optimal (n : ℕ) :
    let f := fun x : Word (n+3) => p.plainFace x * p.network (program (fun _ => 2)) x
    p.OnFace f ∧ (∃ d, keep d ∧ cost d = n+3 ∧ p.moment f d ≠ 0) ∧
    ∀ e, p.moment f e ≠ 0 → cost e = n+3 := by
  dsimp only
  rw [p.bare_face_cap]
  refine ⟨p.faceWeight_on,?_,fun d h => p.face_spectrum d h⟩
  have hz := (p.face_hit n).trans_ne one_ne_zero
  obtain ⟨d,hd,_,_,hne⟩ := p.prune (p.exact_face p.faceWeight_on) _ hz
  exact ⟨d,hd,p.face_spectrum _ hne,hne⟩

/-- The two fixed sides respond to a common word, if and only if
    the seam with this face has a nonzero retained reading of cost at most n. -/
theorem face_glue (hn : 3 ≤ n) (l r : Table K n) (hl : p.OnFace l) :
    (∃ x, l x ≠ 0 ∧ r x ≠ 0) ↔
    ∃ d, keep d ∧ cost d ≤ n ∧ p.moment (fun x => l x * r x) d ≠ 0 := by
  have he : p.OnFace (fun x => l x * r x) := fun x h => hl x (left_ne_zero_of_mul h)
  simpa only [ne_eq,mul_eq_zero,not_or] using p.face_bound hn _ he

end Palette
end Xinghan.Boundary
