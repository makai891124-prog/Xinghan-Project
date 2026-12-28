import FifteenProject

/-!
双向限制。合法状态约束整张读数表，反过来表中的任何一点都受同一顶点的
三项关系约束。若某一步第一次归零，此前的整张表必有一个指定的平移周期。
-/

namespace Xinghan.Marked

open Q
variable {E : Type}

def Bit (x : Q) := x = 0 ∨ x = 1

theorem bit_add {x y : Q} (hx : Bit x) (hy : Bit y) : Bit (x+y) := by
  rcases hx with h|h <;> rcases hy with k|k <;> simp [h,k,Bit]

theorem square_add (u v : Q) : (u+v)*(u+v) = u*u+v*v := by
  rw [spread,splash,splash,prodQ v u,assocQ,← assocQ (u*v),doubleQ,zero_add]

theorem bit_square {x : Q} (h : Bit x) : x*x = x := by
  rcases h with e|e <;> simp [e]

theorem bit_ne {x : Q} (h : Bit x) : x ≠ 0 ↔ x = 1 := by
  rcases h with e|e <;> simp [e,one_nz,Ne.symm one_nz]

theorem step_square (i : P) (u v w : Q) :
    step i u v w * step i u v w = step (-i) (u*u) (v*v) (w*w) := by
  rw [step,step,square_add,square_add,swapMul (exp i),swapMul (exp (-i)),square_exp,square_exp]

variable [DecidableEq E]

theorem flat_bit (s : List E) (fs : List (Star E)) (d : E → P) : Bit (flat s fs d) := by
  induction fs generalizing d with
  | nil => unfold flat delta; split <;> simp [Bit]
  | cons v fs ih => exact bit_add (bit_add (ih _) (ih _)) (ih _)

theorem filter_bit (fs : List (Star E)) (r : (E → P) → Q) (h : ∀ d, Bit (r d))
    (d : E → P) : Bit (filterRows fs r d) := by
  induction fs generalizing d with
  | nil => exact h _
  | cons v fs ih => exact bit_add (ih _) (ih _)

theorem Z_bit (s : List E) (hs : s.Nodup) (fs : List (Star E)) (h : Covers s fs) (d : E → P) :
    Bit (Z s fs d) := by
  rw [← parity_eq s hs fs h]
  exact filter_bit fs _ (flat_bit s fs) d

theorem read_square (s : List E) (f : (E → P) → Q) (d : E → P) :
    read s f d * read s f d = read s (fun c => f c * f c) (fun x => -d x) := by
  induction s generalizing f with
  | nil => rfl
  | cons x s ih => rw [read,read,step_square,ih,ih,ih]

theorem Z_reflect (s : List E) (hs : s.Nodup) (fs : List (Star E)) (h : Covers s fs)
    (d : E → P) : Z s fs (fun x => -d x) = Z s fs d := by
  have self : (fun c => test fs c * test fs c) = test fs := by
    funext c
    unfold test; split <;> simp
  have k := read_square s (test fs) d
  rw [self] at k
  exact k.symm.trans (bit_square (Z_bit s hs fs h d))

theorem Z_diag (s : List E) (hs : s.Nodup) (fs : List (Star E)) (h : Covers s fs)
    (v : Star E) (hv : v ∈ fs) (i : P) (d : E → P) : Z s fs (diag v i d) = Z s fs d := by
  rw [Z,Z,← read_diag s hs v (h v hv)]
  have eq : (fun c => exp (i * total v c) * test fs c) = test fs := by
    funext c
    by_cases t : Proper fs c
    · have r := t v hv
      rw [passes,sum_zero_iff,split_iff] at r
      rw [total,r.1,timesz,exp_zero,one_mul]
    rw [test_bad _ _ t,mul0]
  rw [eq]

theorem Z_tilt (s : List E) (hs : s.Nodup) (fs : List (Star E)) (h : Covers s fs)
    (v : Star E) (hv : v ∈ fs) (d : E → P) :
    Z s fs d = Z s fs (tilt v .a d) + Z s fs (tilt v .b d) := by
  unfold Z
  rw [← read_tilt s hs v (h v hv),← read_tilt s hs v (h v hv),← read_add]
  congr 1
  funext c
  by_cases t : Proper fs c
  · have f := (factor_ok _ _ (t v hv)).2
    rw [← spread,atimes,btimes,show exp (turn v c) + exp (-turn v c) = 1 from f,one_mul]
  rw [test_bad _ _ t,mul0,mul0,add0]

theorem Z_additive (s : List E) (hs : s.Nodup) (fs : List (Star E)) (h : Covers s fs)
    (v : Star E) (hv : v ∈ fs) (d : E → P) :
    Z s fs (bump v.1 .a d) + Z s fs (bump v.2.1 .a d) + Z s fs (bump v.2.2 .a d) = 0 := by
  obtain ⟨hx,hy,hu⟩ := h v hv
  unfold Z
  rw [← read_shift s hs _ hx, ← read_shift s hs _ hy, ← read_shift s hs _ hu,
      ← read_add,← read_add, ← read_zero s d]
  congr 1
  funext c
  rw [← spread,← spread,atimes,atimes,atimes]
  by_cases t : Proper fs c
  · rw [show exp (c v.1) + exp (c v.2.1) + exp (c v.2.2) = 0 from t v hv,zero_mul]
  rw [test_bad _ _ t,mul0]

theorem tilt_add (v : Star E) (i j : P) (d : E → P) :
    tilt v i (tilt v j d) = tilt v (j+i) d := by
  unfold tilt
  rw [bump_comm v.1 v.2.1,bump_add,bump_add,invp]

@[simp]
theorem tilt_zero (v : Star E) (d : E → P) : tilt v .z d = d := by
  rw [tilt,show -P.z = .z from rfl,bump_zero,bump_zero]

theorem neg_bump (x : E) (k : P) (d : E → P) :
    (fun y => -bump x k d y) = bump x (-k) (fun y => -d y) := by
  funext y
  by_cases h : y = x
  · subst y; rw [bump_at,bump_at,invp]
  rw [bump_off h,bump_off h]

theorem neg_tilt (v : Star E) (i : P) (d : E → P) :
    (fun y => -tilt v i d y) = tilt v (-i) (fun y => -d y) := by
  unfold tilt
  rw [neg_bump,neg_bump]

theorem bare_vanish (s : List E) (hs : s.Nodup) (fs : List (Star E)) (h : Covers s fs)
    (v : Star E) (hv : v ∈ fs) : Z s fs bare = 0 := by
  have eq := Z_reflect s hs fs h (tilt v .a bare)
  rw [neg_tilt,show -P.a = .b from rfl,show (fun y : E => -bare y) = bare from rfl] at eq
  rw [Z_tilt s hs fs h v hv bare,eq,doubleQ]

def Period (v : Star E) (r : (E → P) → Q) := ∀ d, r (tilt v .a d) = r d

theorem diff_fails (v : Star E) (r : (E → P) → Q) :
    (∀ d, diffRow v r d = 0) ↔ Period v r := by
  constructor
  · intro h d
    have t := (add_eq_dark _ _).mp (h (tilt v .b d))
    rw [tilt_add,tilt_add,show P.b + .a = .z from rfl,show P.b + .b = .a from rfl,
      tilt_zero] at t
    exact t.symm
  intro h d
  have t := h (tilt v .a d)
  rw [tilt_add,show P.a + .a = .b from rfl] at t
  exact (add_eq_dark _ _).mpr t.symm

theorem flat_origin (s : List E) (hs : s.Nodup) (fs : List (Star E)) (h : Covers s fs) :
    ∃ d, flat s fs d ≠ 0 := by
  apply Classical.byContradiction
  intro no
  have all : ∀ d, read s (planes fs) d = 0 := by
    intro d
    rw [read_planes s hs fs h]
    exact Classical.byContradiction fun t => no ⟨d,t⟩
  have bad := read_separates s hs _ all bare
  have eq : mask s bare = bare := by funext y; simp [mask,bare]
  have ok : planes fs bare = 1 := by
    clear all no bad h
    induction fs with
    | nil => rfl
    | cons v fs ih => rw [planes,ih,mul1]; rfl
  rw [eq,ok] at bad
  exact one_nz bad

theorem first_period (fs : List (Star E)) (r : (E → P) → Q) (start : ∃ d, r d ≠ 0)
    (stop : ∀ d, filterRows fs r d = 0) :
    ∃ l v t, fs = l ++ v :: t ∧ (∃ d, filterRows t r d ≠ 0) ∧ Period v (filterRows t r) := by
  induction fs with
  | nil =>
    obtain ⟨d,hd⟩ := start
    exact False.elim (hd (stop d))
  | cons v fs ih =>
    by_cases last : ∃ d, filterRows fs r d ≠ 0
    · exact ⟨[],v,fs,rfl,last,(diff_fails _ _).mp stop⟩
    obtain ⟨l,u,t,e,a,b⟩ := ih (fun d => Classical.byContradiction fun k => last ⟨d,k⟩)
    exact ⟨v::l,u,t,by rw [e]; rfl,a,b⟩

end Xinghan.Marked
