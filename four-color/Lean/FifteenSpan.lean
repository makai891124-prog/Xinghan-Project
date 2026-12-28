import FifteenPortLevel

/-!
即使不给出约化幂表，只要实际可读坐标包含锚的 1、ω 及各独立轴，
全部允许乘积的二元线性包，正好覆盖 Pay。由此拿掉未来等价里的稀疏表前提。
-/

namespace Xinghan.Marked
open Q

variable {n d : Nat} {w v x : Points n → Q} {a : (Points n → Q) → Prop}

inductive dotSpan (a : (Points n → Q) → Prop) (d : Nat) : (Points n → Q) → Prop where
  | one (t) (h : List.length t = d) (u : ∀ f ∈ t, a f) : dotSpan a d (readDots t)
  | both {f g} (u : dotSpan a d f) (v : dotSpan a d g) : dotSpan a d (fun i => f i + g i)

theorem span_to_pay (h : Actual a) {f : Points n → Q} (g : dotSpan a d f) : Pay n d f := by
  induction g with
  | one t w u =>
    subst d
    exact pay_inputs t (fun f p => h.affine _ (u f p))
  | both _ _ u v => exact .add u v

theorem span_mono (h : Actual a) (p : Powers n) (w : wt p ≤ d) :
    dotSpan a d (nmul p) := by
  obtain ⟨t,g,u,f⟩ := actual_powers h p
  have e : readDots (List.replicate (d-wt p) (fun _ => 1) ++ t) = nmul p := by
    rw [anchor_remove,f]
  rw [← e]
  refine .one _ (by rw [List.length_append,List.length_replicate,g]; omega) ?_
  intro y m
  rcases List.mem_append.mp m with z|z
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp z
    exact h.unit
  exact u y z

theorem span_front (h : a x) {f : Points n → Q} (v : dotSpan a d f) :
    dotSpan a (d+1) (fun i => x i * f i) := by
  induction v with
  | one t g u =>
    have b : readDots (x::t) = (fun i => x i * readDots t i) := rfl
    rw [← b]
    refine .one _ (by simp [g]) ?_
    intro y m
    rcases List.mem_cons.mp m with rfl|t
    · exact h
    exact u y t
  | both _ _ u v => simp only [splash]; exact .both u v

theorem pay_to_span (h : Actual a) {f : Points n → Q} (g : Pay n d f) : dotSpan a d f := by
  induction g with
  | full p w => exact span_mono h p (Nat.le_of_eq w)
  | low p c w =>
    cases d with
    | zero => omega
    | succ d =>
      have b := span_mono h p (d:=d) (by omega)
      have v := span_front h.unit b
      have u := span_front h.next b
      rcases c with _|(_|_|_)
      · simpa only [← spread,doubleQ,zero_mul,show Q.dark = 0 from rfl] using dotSpan.both v v
      · exact v
      · exact u
      · simpa only [← spread,show (1:Q)+exp .a = exp .b from rfl] using dotSpan.both v u
  | add _ _ u v => exact .both u v

theorem response_add (w f g : Points n → Q) :
    response w (fun i => f i + g i) = response w f + response w g := by
  simp only [response,splash,collect_add,echo_add]

theorem on_span (h : sameDots w v a d) {f} (u : dotSpan a d f) :
    response w f = response v f := by
  induction u with
  | one t b u => exact h t b u
  | both _ _ i j => rw [response_add,response_add,i,j]

theorem all_future (h : Actual a) : sameFuture w v d ↔ sameDots w v a d := by
  refine ⟨future_now h,?_⟩
  intro e r s t k f g
  apply on_span e
  apply pay_to_span h
  apply cups_pay
  rw [← k,← List.length_append]
  exact pay_inputs _ (fun i z => (List.mem_append.mp z).elim (f i) (g i))

theorem quiet_iff (h : Actual a) :
    quiet w x d ↔ sameDots (tagged w x) (fun _ => 0) a d := by
  have u (f : Points n → Q) : response (fun _ => 0) f = 0 := by
    simp only [response,zero_mul,collect_empty]
    rfl
  constructor
  · rintro g t rfl p
    rw [u,g _ (pay_inputs _ (fun j r => h.affine j (p j r)))]
  intro g f p
  exact (on_span g (pay_to_span h p)).trans (u f)

end Xinghan.Marked
