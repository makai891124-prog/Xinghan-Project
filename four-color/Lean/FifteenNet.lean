import FifteenRead

/-!
同一条边在两个端点读同一个指数。允许平行边，名字不同即可。
此处只用到三端口约束，尚未使用平面性，因而也能测试非平面反例。
-/

namespace Xinghan.Marked

open Q

abbrev Star (E : Type) := E × E × E
abbrev Corner (E : Type) := E × E

variable {E : Type}

def distinct (i j k : P) := i ≠ j ∧ j ≠ k ∧ k ≠ i

theorem sum_zero_iff (i j k : P) :
    exp i + exp j + exp k = 0 ↔ distinct i j k := by
  unfold distinct
  cases i <;> cases j <;> cases k <;> decide

theorem split_iff (i j k : P) :
    distinct i j k ↔ i+j+k = .z ∧ i ≠ j := by
  unfold distinct
  cases i <;> cases j <;> cases k <;> decide

theorem star_unit (i j k : P) (h : distinct i j k) :
    exp i * exp j * exp k = 1 := by
  rw [← exp_add,← exp_add,((split_iff _ _ _).mp h).1]; rfl

def passes (v : Star E) (c : E → P) :=
  exp (c v.1) + exp (c v.2.1) + exp (c v.2.2) = 0

def Proper (fs : List (Star E)) (c : E → P) := ∀ v ∈ fs, passes v c

def Covers (s : List E) (fs : List (Star E)) :=
  ∀ v ∈ fs, v.1 ∈ s ∧ v.2.1 ∈ s ∧ v.2.2 ∈ s

def test (fs : List (Star E)) (c : E → P) : Q :=
  if fs.all (fun v => decide (exp (c v.1) + exp (c v.2.1) + exp (c v.2.2) = 0)) then 1 else 0

theorem test_ok (fs : List (Star E)) (c : E → P) (h : Proper fs c) :
    test fs c = 1 := by
  unfold test
  split
  · rfl
  next he =>
    exact False.elim (he (List.all_eq_true.mpr fun v hv => decide_eq_true (h v hv)))

theorem test_bad (fs : List (Star E)) (c : E → P) (h : ¬Proper fs c) :
    test fs c = 0 := by
  unfold test
  split
  next he =>
    unfold Proper passes at h
    exact False.elim (h (fun v hv => of_decide_eq_true (List.all_eq_true.mp he v hv)))
  · rfl

theorem test_one (fs : List (Star E)) (c : E → P) :
    test fs c = 1 ↔ Proper fs c := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro r
    exact one_nz (h.symm.trans (test_bad fs c r))
  exact test_ok fs c

theorem test_ext (fs : List (Star E)) (f g : (E → P) → Q)
    (h : ∀ c, Proper fs c → f c = g c) :
    (fun c => f c * test fs c) = (fun c => g c * test fs c) := by
  funext c
  by_cases hc : Proper fs c
  · rw [h _ hc]
  rw [test_bad fs c hc,mul0,mul0]

theorem proper_cons (v : Star E) (fs : List (Star E)) (c : E → P) :
    Proper (v::fs) c ↔ passes v c ∧ Proper fs c := by
  simp [Proper]

section

variable [DecidableEq E]

def Z (s : List E) (fs : List (Star E)) (d : E → P) : Q :=
  read s (test fs) d

def edges : List (Star E) → List E
  | [] => []
  | (x,y,u) :: fs => x :: y :: u :: edges fs

theorem edge_covers (fs : List (Star E)) : Covers (edges fs).eraseDups fs := by
  have aux : Covers (edges fs) fs := by
    induction fs with
    | nil => simp [Covers]
    | cons v fs ih =>
      rcases v with ⟨x,y,u⟩
      intro w hw
      rcases List.mem_cons.mp hw with eq|hm
      · subst w; simp [edges]
      have := ih w hm
      simp only [edges,List.mem_cons]
      exact ⟨.inr (.inr (.inr this.1)),.inr (.inr (.inr this.2.1)),.inr (.inr (.inr this.2.2))⟩
  intro v hv
  simpa using aux v hv

theorem proper_mask (s : List E) (fs : List (Star E)) (h : Covers s fs)
    (c : E → P) (hc : Proper fs c) : Proper fs (mask s c) := by
  intro v hv
  obtain ⟨hx,hy,hu⟩ := h v hv
  simpa only [passes,mask,ite_true,hx,hy,hu] using hc v hv

theorem marked_iff (s : List E) (hs : s.Nodup) (fs : List (Star E)) (h : Covers s fs) :
    (∃ d, Z s fs d ≠ 0) ↔ ∃ c, Proper fs c := by
  constructor
  · rintro ⟨d,hd⟩
    apply Classical.byContradiction
    intro no
    have ht : test fs = fun _ => 0 := funext fun c => test_bad fs c (fun hc => no ⟨c,hc⟩)
    apply hd
    rw [Z,ht,read_zero]
  rintro ⟨c,hc⟩
  apply Classical.byContradiction
  intro no
  have hb : ∀ d, read s (test fs) d = 0 := by
    intro d
    exact Classical.byContradiction fun ne => no ⟨d,ne⟩
  exact one_nz ((test_ok fs _ (proper_mask s fs h c hc)).symm.trans
    (read_separates s hs _ hb c))

end

/-- Time slices share one color on every edge. Splitting the dots at a seam changes no reading. -/
def weight : List E → (E → P) → (E → P) → Q
  | [], _, _ => 1
  | x :: s, d, c => exp (d x * c x) * weight s d c

theorem weight_join (s : List E) (d t c : E → P) :
    weight s (fun x => d x + t x) c = weight s d c * weight s t c := by
  induction s with
  | nil => rfl
  | cons x s ih => rw [weight,weight,weight,distp,exp_add,ih,swapMul]

theorem weight_turn (s : List E) (d c : E → P) :
    weight s (fun x => -d x) c = weight s d c * weight s d c := by
  have k : (fun x => -d x) = fun x => d x + d x := funext fun x => (pp _).symm
  rw [k,weight_join]

end Xinghan.Marked
