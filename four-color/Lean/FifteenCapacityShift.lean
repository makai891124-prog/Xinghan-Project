import FifteenFuture

/-!
不必先算扩张后的高次项。若有 r 个共同新盘，z 条共同新横档，
新增后的 j 个点能读出非零，则旧问题至少能在 j+z-2r 颗点时读出非零。
这个次数总是非负。于是相同锚下，最低辅助点数与实际度数的差不会减少。
-/

namespace Xinghan.Marked
open Q

variable {n d : Nat} {l : Cloud n} {allow : (Points n → Q) → Prop}

theorem cap_too_low {f : Points (n+1) → Q} (a : Pay (n+1) d f) (s : d < 2) :
    capRead f = (fun _ => 0) := by
  have k (i : Nat) (h : i < 2) : cupSum i = 0 := by
    match i with
    | 0 | 1 => rfl
    | _+2 => omega
  induction a with
  | full p e =>
    cases p with
    | cons i t =>
      simp only [wt] at e
      simp only [cap_mono,k i (by omega),zero_mul]
  | low p c e =>
    cases p with
    | cons i t =>
      simp only [wt] at e
      simp only [cap_scale,cap_mono,k i (by omega),zero_mul,mul0]
  | add _ _ u v => rw [cap_linear,u,v]; simp only [zero_add]

theorem close_blank (n r : Nat) :
    closeCups n r (fun _ => 0) = (fun _ => 0) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [closeCups]
    exact (congrArg (closeCups n r) (cap_too_low (pay_blank (n+r+1) 0) (by decide))).trans ih

theorem cups_too_low (r : Nat) {f : Points (n+r) → Q} (a : Pay (n+r) d f)
    (s : d < 2*r) : closeCups n r f = (fun _ => 0) := by
  induction r generalizing d with
  | zero => omega
  | succ r ih =>
    rw [closeCups]
    by_cases u : d < 2
    · exact (congrArg (closeCups n r) (cap_too_low a u)).trans (close_blank n r)
    apply ih (d:=d-2)
    · apply cap_drop
      rw [show d-2+2 = d by omega]
      exact a
    omega

def thresholdAt (l : Cloud n) (allow : (Points n → Q) → Prop) (m : Nat) :=
  ∀ j : Nat, hitsAt l allow j ↔ m ≤ j

theorem threshold_of_top (a : Actual allow) {k : Nat} {p : Powers n} {c : Q}
    (b : leading l k p c) : ∃ m, thresholdAt l allow m := by
  by_cases h : baseTop l k
  · refine ⟨k+1,fun j => ?_⟩
    rw [exact_limit a b]
    constructor
    · intro q; exact q.2 h
    intro q; exact ⟨by omega, fun _ => q⟩
  refine ⟨k,fun j => ?_⟩
  rw [exact_limit a b]
  exact ⟨fun q => q.1,fun q => ⟨q,fun u => False.elim (h u)⟩⟩

theorem pull_success (a : Actual allow) (red : reducedRows l)
    {r : Nat} {f : Points (n+r) → Q} (q : Pay (n+r) d f)
    (e : echo (sense l (closeCups n r f)) = 1) :
    2*r ≤ d ∧ hitsAt l allow (d-2*r) := by
  have u : 2*r ≤ d := by
    apply Nat.le_of_not_gt
    intro m
    rw [cups_too_low r q m] at e
    simp only [sense,mul0,collect_empty] at e
    exact one_nz e.symm
  refine ⟨u,?_⟩
  apply Classical.byContradiction
  intro z
  have w := (hidden_iff a red).mpr z
  have v : Pay (n+r) (d-2*r+2*r) f := by rwa [show d-2*r+2*r=d by omega]
  exact one_nz (e.symm.trans (hidden_pay w (cups_pay r v)))

theorem common_expansion (a : Actual allow) (red : reducedRows l)
    {m r : Nat} (b : thresholdAt l allow m)
    (s t : List (Points (n+r) → Q))
    (hs : ∀ f ∈ s, Pay (n+r) 1 f) (ht : ∀ f ∈ t, Pay (n+r) 1 f)
    (e : echo (sense l (closeCups n r (readDots (s++t)))) = 1) :
    m + 2*r ≤ s.length + t.length := by
  have q := pay_inputs (s++t) (fun f p => (List.mem_append.mp p).elim (hs f) (ht f))
  obtain ⟨u,v⟩ := pull_success a red q e
  have g := (b _).mp v
  rw [List.length_append] at u g
  omega

end Xinghan.Marked
