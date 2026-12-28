import FifteenContactGrade

/-!
按 k=3,2,1,0 的顺序是 1,2,2,1 个二元维度。
理想条件只需检查对两种生成元的乘法封闭，此处同时列入第三条边。
-/

namespace Xinghan.Marked.Contact
open Q

structure Graded (I : Signal) : Prop where
  zero : ∀ k, I k 0
  add : ∀ k x y, I k x → I k y → I k (x+y)
  bounded : ∀ k x, I k x → x ≠ 0 → 0 ≤ k ∧ k ≤ 3
  ends : ∀ k x, I k x → k=0 ∨ k=3 → Bit x
  step : ∀ k x, I k x → 0 < k → ∀ p : P, I (k-1) (slice (k-1) (exp p * x))

variable {I R S : Signal} {k : Int} {x : Q}

theorem slice_add (k : Int) (x y : Q) : slice k (x+y) = slice k x + slice k y := by
  by_cases z0 : k=0
  · simp [slice,z0,echo_add]
  simp [slice,z0]

theorem span_cap (w : Span R k x) (ne : x ≠ 0) : 0 ≤ k ∧ k ≤ 3 := by
  induction w with
  | zero => exact (ne rfl).elim
  | dot u v _ => exact ⟨u,v⟩
  | @add x y _ _ i j =>
    by_cases z0 : x=0
    · exact j (by simpa [z0] using ne)
    exact i z0

theorem span_bit (h : Law R) (w : Span R k x) (ends : k=0 ∨ k=3) : Bit x := by
  induction w with
  | zero => exact .inl rfl
  | @dot x _ _ g =>
    rcases ends with rfl|rfl
    · exact echo_bit x
    exact (echo_null _).mp (h.short 3 x g (by decide) (by decide))
  | add _ _ i j => exact bit_add i j

theorem span_step (h : Law R) (w : Span R k x) (pos : 0<k) (p : P) :
    Span R (k-1) (slice (k-1) (exp p * x)) := by
  induction w with
  | zero =>
    have eq : slice (k-1) (exp p * 0) = 0 := by simp [slice,echo]
    rw [eq]
    exact .zero
  | @dot x _ _ g =>
    rw [show slice k x = x by simp [slice,show k ≠ 0 by omega]]
    exact .dot (by omega) (by omega) (h.place _ _ g p)
  | add _ _ i j =>
    rw [splash,slice_add]
    exact .add i j

theorem graded (h : Law R) : Graded (space R) where
  zero _ := .zero
  add _ _ _ := Span.add
  bounded _ _ := span_cap
  ends _ _ := span_bit h
  step _ _ := span_step h

def lift (I : Signal) : Signal := fun j v => j<0 ∨ I j (slice j v)

theorem lift_law (h : Graded I) : Law (lift I) := by
  constructor
  · intro j v m p
    by_cases pos : 0<j
    · have y := m.resolve_left (by omega)
      rw [slice,ite_eq_right (show j ≠ 0 by omega)] at y
      exact .inr (h.step _ _ y pos p)
    exact .inl (by omega)
  intro j v m pos trip
  have y := m.resolve_left (by omega)
  rw [slice,ite_eq_right (show j ≠ 0 by omega)] at y
  apply (echo_null v).mpr
  by_cases z0 : v=0
  · exact .inl z0
  have := h.bounded _ _ y z0
  exact h.ends _ _ y (by omega)

theorem lift_eq (h : Graded I) : space (lift I) = I := by
  funext j v
  apply propext
  constructor
  · intro w
    change Span (lift I) j v at w
    induction w with
    | zero => exact h.zero _
    | dot pos _ g => exact g.resolve_left (by omega)
    | add _ _ r s => exact h.add _ _ _ r s
  intro m
  by_cases z0 : v=0
  · subst v; exact Span.zero
  have bounds := h.bounded _ _ m z0
  by_cases k0 : j=0
  · subst j
    have unit := (h.ends _ _ m (Or.inl rfl)).resolve_left z0
    subst v
    exact Span.dot (x:=exp .a) bounds.1 bounds.2 (Or.inr m)
  have eq : slice j v = v := by simp [slice,k0]
  have y := Span.dot (R:=lift I) (x:=v) bounds.1 bounds.2 (Or.inr (by rw [eq];exact m))
  rw [eq] at y
  exact y

theorem all_reached {sample : Kind → Signal} (r : Rich sample) (h : Graded I) :
    ∃ c : Kind, space (sample c) = I ∧ ∀ u, space (sample u) = I → u=c := by
  let c := kind (lift I)
  have eq (u : Kind) : space (sample u) = I ↔ u=c := by
    calc
      _ ↔ space (sample u) = space (lift I) := by rw [lift_eq h]
      _ ↔ kind (sample u) = kind (lift I) := (same_space (r u).1 (lift_law h)).symm
      _ ↔ u=c := by rw [(r u).2]
  exact ⟨c,(eq c).mpr rfl,fun u k => (eq u).mp k⟩

theorem top_neutral (h : Law R) :
    kind R = .three ↔ ∀ T, Law T → (Vertex R T ↔ Avoid T 0 .z) := by
  constructor
  · intro e T g
    rw [vertex_flip,← ask_ok g h,e,prompt_three,← total g]
    rfl
  intro all
  let T := tester 0 .a
  have g : Law T := tester_law _ _ (Or.inl (by decide))
  have q := (all T g).mpr ⟨.a,Or.inr ⟨rfl,rfl⟩,by decide⟩
  have t := (high_detect h).mp ((detect h 3 .a).mp q)
  have y : (behavior (kind R)).high := by rw [← total h];exact t
  generalize kind R = c at *
  cases c <;> simp [behavior] at y ⊢

theorem no_separate_edge :
    (∀ i d, ask (.two none) (wireQuestion i d) = ask .three (wireQuestion i d)) ∧
    ask (.two none) .zero ≠ ask .three .zero := by
  refine ⟨?_,by decide⟩
  intro i d
  apply bit_same
  rw [wire_is_question,wire_is_question]
  rfl

end Xinghan.Marked.Contact
