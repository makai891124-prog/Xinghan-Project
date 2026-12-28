import FifteenSixteen

/-!
26 个顶点，两条指定路线。权函数直接由两套五张盘、九根横档的形式给出。
左路的所有一次读法都消失，右路在实边 22 成功。
这里核验四值求和与二进制斜率。几何轨迹与形式的相符由独立程序复核。
-/

namespace Xinghan.Marked
open Q

def dark26 : Points 3 → Q
  | .cons x (.cons y (.cons z .nil)) =>
    exp .b * 1 * (1+z) * y * (exp .a+x) * exp .a * z *
    (1+y+z) * (exp .a+y) * (exp .b+x) * (1+x+y) * x * y * y

def light26 : Points 3 → Q
  | .cons x (.cons y (.cons z .nil)) =>
    (exp .a+z) * (exp .a+x+y) * (exp .a+y) * exp .b * 1 *
    (x+y+z) * x * (exp .b+x) * (exp .b+x+y+z) * exp .a * z * 1 * y * z

def axes26 (i j k : Nat) : Powers 3 := .cons i (.cons j (.cons k .nil))

set_option maxHeartbeats 3000000 in
theorem four_moments :
    (collectQ fun p => dark26 p * nmul (axes26 1 0 0) p) = 0 ∧
    (collectQ fun p => dark26 p * nmul (axes26 0 1 0) p) = 1 ∧
    (collectQ fun p => dark26 p * nmul (axes26 0 0 1) p) = 1 ∧
    collectQ dark26 = 0 ∧ collectQ light26 = 1 := by decide

theorem three_axes (p : Powers 3) (e : wt p = 1) :
    p = axes26 1 0 0 ∨ p = axes26 0 1 0 ∨ p = axes26 0 0 1 := by
  match p with
  | .cons i (.cons j (.cons k .nil)) =>
    simp only [wt] at e
    simp only [axes26,Word.cons.injEq,and_true]
    omega

theorem axes_free (p : Powers 3) (e : wt p = 0) : p = axes26 0 0 0 := by
  match p with
  | .cons i (.cons j (.cons k .nil)) =>
    simp only [wt] at e
    simp only [axes26,Word.cons.injEq,and_true]
    omega

theorem dark26_vanish {f : Points 3 → Q} (v : Pay 3 1 f) :
    response dark26 f = 0 := by
  obtain ⟨a,b,c,d,_⟩ := four_moments
  induction v with
  | full p u =>
    unfold response
    rcases three_axes p u with rfl|rfl|rfl
    · rw [a]; rfl
    · rw [b]; rfl
    rw [c]; rfl
  | low p t u =>
    have g : ∀ x, nmul p x = 1 := by
      rw [axes_free p (by omega)]
      exact blanks_at
    unfold response
    simp only [g,mul1,prodQ _ t,collect_scale,d,mul0]
    rfl
  | add _ _ i j => rw [response_add,i,j,zero_add]

theorem dark26_future : sameFuture dark26 (fun _ => 0) 1 := by
  intro r s t k a b
  have p := pay_inputs (s++t) (fun f m => (List.mem_append.mp m).elim (a f) (b f))
  rw [List.length_append,k] at p
  rw [dark26_vanish (cups_pay r p)]
  simp only [response,zero_mul,collect_empty]
  rfl

theorem light26_edge : response light26 (fun _ => exp .a) = 1 := by
  unfold response
  simp only [prodQ _ (exp .a),collect_scale,four_moments.2.2.2.2]
  rfl

end Xinghan.Marked
