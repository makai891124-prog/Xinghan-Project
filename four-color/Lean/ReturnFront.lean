import EarlyRun

/-!
# 两轮换色中，输入差异能传到哪些点？

若同一点在交换前同色而在交换后异色，两份着色只在一侧把它收入根分量。
在这一侧沿路倒查，必遇见一个点在交换前已对两种色的归属有不同读数。
到这个点以前，路径始终位于两个根分量的单侧差中。
初末投影分别相同的两份受阻实现，起初实色相异的每个点都必须在五步内被区别命中。
-/

namespace Xinghan.ReturnFront

open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Link Walk Two Adj switchAt)
open Xinghan.Fixed (run5 back5 lanePin runHit turn pos paletteAt)
open Classical

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c d : V → Color} {u z : V} {E : V → V → Prop}
  {a b : Color} {root : V} {n : Nat}

/-- 从 z 开始沿 c 侧独有的根分量走到 u。
    z 在 d 侧已经脱离双色集合，其余点在两侧仍属于双色集合。 -/
def Branch (E : V → V → Prop) (c d : V → Color) (a b : Color) (root z u : V) :=
  ¬ Two d a b z ∧
  Walk E (fun j => Link E c a b root j ∧ ¬ Link E d a b root j ∧ (j = z ∨ Two d a b j)) z u

theorem branch_of_miss (path : Link E c a b root u) (miss : ¬ Link E d a b root u) :
    ∃ z, c z ≠ d z ∧ Branch E c d a b root z u := by
  have seed {j : V} (h : Link E c a b root j) (outside : ¬ Two d a b j) :
      ∃ z, c z ≠ d z ∧ Branch E c d a b root z j := by
    refine ⟨j,?_,outside,.start ⟨h,fun k => outside k.ends,Or.inl rfl⟩⟩
    intro eq
    apply outside
    unfold Two
    rw [← eq]
    exact h.ends
  induction path with
  | start h => exact seed (.start h) (fun ht => miss (.start ht))
  | step prev edge h ih =>
    rename_i _ j
    by_cases ht : Two d a b j
    · obtain ⟨y,ne,first,way⟩ := ih (fun earlier => miss (earlier.step edge ht))
      exact ⟨y,ne,first,way.step edge ⟨prev.step edge h,miss,Or.inr ht⟩⟩
    · exact seed (prev.step edge h) ht

/-- 每个时间步只允许原地延续或沿一个根分量的单侧差传播。 -/
def Step (E : V → V → Prop) (c d : V → Color) (a b : Color) (root z u : V) :=
  z = u ∨ Branch E c d a b root z u ∨ Branch E d c a b root z u

theorem source (diff : switchAt E c a b root u ≠ switchAt E d a b root u) :
    ∃ z, c z ≠ d z ∧ Step E c d a b root z u := by
  by_cases old : c u = d u
  · unfold switchAt at diff
    by_cases hc : Link E c a b root u <;> by_cases hd : Link E d a b root u
    · exact False.elim (diff (by rw [Kempe.paint_in hc,Kempe.paint_in hd,old]))
    · obtain ⟨j,ne,br⟩ := branch_of_miss hc hd
      exact ⟨j,ne,Or.inr (Or.inl br)⟩
    · obtain ⟨j,ne,br⟩ := branch_of_miss hd hc
      exact ⟨j,Ne.symm ne,Or.inr (Or.inr br)⟩
    · exact False.elim (diff (by rw [Kempe.paint_out hc,Kempe.paint_out hd,old]))
  · exact ⟨u,old,Or.inl rfl⟩

/-- n 步的空间证书。经过每一步时都使用当时的两份完整着色。 -/
def Chain (G : Graph V) (v : V) (x : Seat → V) (f : Ink → Color)
    (c d : V → Color) (z : V) : Nat → V → Prop
  | 0, j => z = j
  | i+1, j => ∃ y, Chain G v x f c d z i y ∧
      Step (cut G v).edge (run5 G v x f c i) (run5 G v x f d i)
        (paletteAt f i A) (paletteAt f i C) (pos x (turn i) p) y j

theorem run_source (diff : run5 G v x f c n u ≠ run5 G v x f d n u) :
    ∃ z, c z ≠ d z ∧ Chain G v x f c d z n u := by
  induction n generalizing u with
  | zero => exact ⟨u,diff,rfl⟩
  | succ i ih =>
    rw [run5,run5,Fixed.move,Fixed.move] at diff
    obtain ⟨y,ne,step⟩ := source diff
    obtain ⟨j,orig,prev⟩ := ih ne
    exact ⟨j,orig,y,prev,step⟩

theorem chain_stay (G : Graph V) (v : V) (x : Seat → V) (f : Ink → Color)
    (c d : V → Color) (z : V) (i : Nat) : Chain G v x f c d z i z := by
  induction i with
  | zero => rfl
  | succ _ ih => exact ⟨z,ih,Or.inl rfl⟩

theorem back_source (diff : back5 G v x f c l u ≠ back5 G v x f d l u) :
    ∃ z, c z ≠ d z ∧ Chain G v x f c d z 5 u := by
  by_cases hu : u ∈ l
  · rw [back5,back5,ite_eq_left hu,ite_eq_left hu,Fixed.runRole,Fixed.runRole] at diff
    apply run_source
    exact fun eq => diff (by rw [eq])
  · rw [back5,back5,ite_eq_right hu,ite_eq_right hu] at diff
    exact ⟨u,diff,chain_stay _ _ _ _ _ _ _ _⟩

def Relay (G : Graph V) (v : V) (x : Seat → V) (l : List V) (f : Ink → Color)
    (c d : V → Color) (z u : V) : Prop :=
  ∃ y, Chain G v x f c d z 5 y ∧ Chain G v x f (back5 G v x f c l) (back5 G v x f d l) y 5 u

theorem ten_source
    (diff : back5 G v x f (back5 G v x f c l) l u ≠ back5 G v x f (back5 G v x f d l) l u) :
    ∃ z, c z ≠ d z ∧ Relay G v x l f c d z u := by
  obtain ⟨y,ne,last⟩ := back_source diff
  obtain ⟨j,orig,first⟩ := back_source ne
  exact ⟨j,orig,y,first,last⟩

/-! ## 根分量成员记录的逐点约束 -/

theorem both_flipped {i j : Color} (ne : i ≠ j) (hi : i = a ∨ i = b)
    (hj : j = a ∨ j = b) : Kempe.flip a b i = j ∧ Kempe.flip a b j = i := by
  rcases hi with h|h <;> rcases hj with k|k
  · exact (ne (h.trans k.symm)).elim
  · rw [h,k,Kempe.flip_left,Kempe.flip_right]
    exact ⟨rfl,rfl⟩
  · rw [h,k,Kempe.flip_left,Kempe.flip_right]
    exact ⟨rfl,rfl⟩
  · exact (ne (h.trans k.symm)).elim

/-- 一次命中状态相同，顶点的两份实色至多对调。 -/
theorem unordered_step (ne : c u ≠ d u)
    (same : Link E c a b root u ↔ Link E d a b root u) :
    let t := switchAt E c a b root u
    let s := switchAt E d a b root u
    (t = c u ∧ s = d u) ∨ (t = d u ∧ s = c u) := by
  by_cases hc : Link E c a b root u
  · have hd := same.mp hc
    right
    simp only [switchAt,Kempe.paint_in hc,Kempe.paint_in hd]
    exact both_flipped ne hc.ends hd.ends
  · have hd := mt same.mpr hc
    left
    exact ⟨Kempe.paint_out hc,Kempe.paint_out hd⟩

theorem unordered_run (ne : c u ≠ d u)
    (same : ∀ i < n, runHit G v x f c i u ↔ runHit G v x f d i u) :
    (run5 G v x f c n u = c u ∧ run5 G v x f d n u = d u) ∨
      (run5 G v x f c n u = d u ∧ run5 G v x f d n u = c u) := by
  induction n with
  | zero => exact .inl ⟨rfl,rfl⟩
  | succ n ih =>
    have prev := ih (fun i h => same i (Nat.lt_succ_of_lt h))
    have diff : run5 G v x f c n u ≠ run5 G v x f d n u := by
      intro eq
      rcases prev with ⟨h,k⟩|⟨h,k⟩
      · exact ne (h.symm.trans (eq.trans k))
      · exact ne (k.symm.trans (eq.symm.trans h))
    rcases unordered_step diff (same n (Nat.lt_succ_self n)) with ⟨r,s⟩|⟨r,s⟩
    · simp only [run5,Fixed.move,r,s]
      exact prev
    · simp only [run5,Fixed.move,r,s]
      exact prev.symm.imp And.symm And.symm

/-- 五次读色后，色表的首位与原来实色的首位合在一起可区分全部四种角色。 -/
theorem pair_injective {word : Shadow.Word} (ch : Shadow.Chart word p f)
    (pair : (f B).1 = (f C).1) {i j : Ink}
    (before : (paletteAt f 5 i).1 = (paletteAt f 5 j).1)
    (after : (f i).1 = (f j).1) : i = j := by
  have outside {k : Ink} (nb : k ≠ B) (nc : k ≠ C) : (f k).1 ≠ (f B).1 := by
    intro eq
    rcases Fixed.two_in_one_bit (f B) (f C) (f k) (fun e => nomatch ch.separate e) pair eq with h|h
    · exact nb (ch.separate h)
    · exact nc (ch.separate h)
  have left := outside (k := A) (by decide) (by decide)
  have right := outside (k := D) (by decide) (by decide)
  have five (k : Ink) : paletteAt f 5 k = f (Shadow.tau k) := by cases k <;> rfl
  rw [five,five] at before
  cases i <;> cases j <;> try rfl
  all_goals
    simp [Shadow.tau,← pair,Bool.eq_not_of_ne left,Bool.eq_not_of_ne right] at before after

open Xinghan.Fixed (Wheel Good Stuck5 runRole)
open Xinghan.Shadow (Chart)

/-- 两份着色在同一点的初末分组分别相同，则初始实色不同的点
    自己必在至少一步中只被一侧的根分量命中。 -/
theorem local_hit (w : Wheel G v x) (hc : Good G v c) (hd : Good G v d)
    (ch : Chart (c ∘ x) p f) (dh : Chart (d ∘ x) p f) (pair : (f B).1 = (f C).1)
    (jc : Stuck5 G v x f c) (jd : Stuck5 G v x f d) (mem : u ∈ l)
    (before : (c u).1 = (d u).1)
    (after : (back5 G v x f c l u).1 = (back5 G v x f d l u).1) (ne : c u ≠ d u) :
    ∃ i < 5, ¬ (runHit G v x f c i u ↔ runHit G v x f d i u) := by
  apply byContradiction
  intro no
  have same (i) (h : i < 5) : runHit G v x f c i u ↔ runHit G v x f d i u :=
    byContradiction fun e => no ⟨i,h,e⟩
  have rc := Fixed.role5_spec w hc ch jc 5 (Nat.le_refl 5) u
  have rd := Fixed.role5_spec w hd dh jd 5 (Nat.le_refl 5) u
  rw [back5,back5,ite_eq_left mem,ite_eq_left mem] at after
  have ord := unordered_run ne same
  have eq : (run5 G v x f c 5 u).1 = (run5 G v x f d 5 u).1 := by
    rcases ord with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b,before]
    · rw [a,b,before]
  rw [← rc,← rd] at eq
  have sameRole := pair_injective ch pair eq after
  have val := rc.symm.trans ((congrArg (paletteAt f 5) sameRole).trans rd)
  rcases ord with ⟨a,b⟩|⟨a,b⟩
  · exact ne (a.symm.trans (val.trans b))
  · exact ne (b.symm.trans (val.symm.trans a))

end Xinghan.ReturnFront
