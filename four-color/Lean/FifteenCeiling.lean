import FifteenMoment

/-!
三次截断的配对。对一个已合并同类项的稀疏表，在临界次数只剩一个系数。
给所有变量小于四的条件，使最高次单项的余量真能用实点补足。
-/

namespace Xinghan.Marked
open Q
variable {n : Nat}

abbrev Cloud (n : Nat) := List (Powers n × Q)

def cloudAt : Cloud n → Points n → Q
  | [], _ => 0
  | (p,c)::l, x => c * nmul p x + cloudAt l x

def sense (l : Cloud n) (f : Points n → Q) := collectQ fun x => cloudAt l x * f x

theorem sense_scale (l : Cloud n) (c : Q) (f : Points n → Q) :
    sense l (fun x => c * f x) = c * sense l f := by
  unfold sense
  rw [← collect_scale]
  apply congrArg collectQ
  funext x
  rw [← massoc,prodQ _ c,massoc]

theorem sense_add (l : Cloud n) (f g : Points n → Q) :
    sense l (fun x => f x + g x) = sense l f + sense l g := by
  simp only [sense,splash,collect_add]

theorem sense_nil (f : Points n → Q) : sense [] f = 0 := by
  simp only [sense,cloudAt,zero_mul,collect_empty]

theorem sense_mono (p d : Powers n) (c : Q) (t : Cloud n) :
    sense ((p,c)::t) (nmul d) = c * dotPair p d + sense t (nmul d) := by
  simp only [sense,cloudAt,spread,massoc,collect_add,collect_scale,dotPair]

def bounded (l : Cloud n) (k : Nat) :=
  ∀ p c, (p,c) ∈ l → underFour p ∧ wt p + k ≤ 3*n

def baseTop (l : Cloud n) (k : Nat) :=
  ∀ p c, (p,c) ∈ l → wt p + k = 3*n → Bit c

def leading (l : Cloud n) (k : Nat) (p : Powers n) (c : Q) :=
  (l.map Prod.fst).Nodup ∧ bounded l k ∧ (p,c) ∈ l ∧ wt p + k = 3*n ∧ c ≠ 0

theorem bounded_tail {a : Powers n × Q} {l : Cloud n} {k : Nat}
    (h : bounded (a::l) k) : bounded l k :=
  fun p c m => h p c (List.mem_cons_of_mem _ m)

theorem sense_lower {l : Cloud n} {k : Nat} (h : bounded l k)
    (d : Powers n) (s : wt d < k) : sense l (nmul d) = 0 := by
  induction l with
  | nil => exact sense_nil _
  | cons a t ih =>
    obtain ⟨p,c⟩ := a
    have u := (h p c List.mem_cons_self).2
    rw [sense_mono,dot_short _ _ (by omega),mul0,ih (bounded_tail h),zero_add]

theorem sense_top_bit {l : Cloud n} {k : Nat} (h : bounded l k) (r : baseTop l k)
    (d : Powers n) (s : wt d = k) : Bit (sense l (nmul d)) := by
  induction l with
  | nil => rw [sense_nil]; exact .inl rfl
  | cons a t ih =>
    obtain ⟨p,c⟩ := a
    obtain ⟨u,w⟩ := h p c List.mem_cons_self
    rw [sense_mono]
    refine bit_add ?_ (ih (bounded_tail h) (fun i m a => r i m (List.mem_cons_of_mem _ a)))
    by_cases a : dotPair p d = 0
    · rw [a,mul0]; exact .inl rfl
    have b := dot_exact _ _ (by omega) a
    have j := fill_size p u
    rw [b] at s
    rw [b,dot_fill p u,mul1]
    exact r p c List.mem_cons_self (by omega)

theorem sense_miss {l : Cloud n} {k : Nat} (h : bounded l k)
    {p : Powers n} (u : underFour p) (w : wt p+k=3*n) (m : p ∉ l.map Prod.fst) :
    sense l (nmul (fillThree p)) = 0 := by
  induction l with
  | nil => exact sense_nil _
  | cons a t ih =>
    obtain ⟨j,c⟩ := a
    have f := h j c List.mem_cons_self
    have b := fill_size p u
    simp only [List.map,List.mem_cons,not_or] at m
    have z : dotPair j (fillThree p) = 0 := by
      apply Classical.byContradiction
      intro ne
      exact m.1 (fill_inj u f.1 (dot_exact _ _ (by omega) ne))
    rw [sense_mono,z,mul0,ih (bounded_tail h) m.2,zero_add]

theorem top_read {l : Cloud n} {k : Nat} {p : Powers n} {c : Q} (h : leading l k p c) :
    sense l (nmul (fillThree p)) = c := by
  have u := (h.2.1 _ _ h.2.2.1).1
  obtain ⟨a,b,m,w,e⟩ := h
  induction l with
  | nil => cases m
  | cons r t ih =>
    obtain ⟨j,d⟩ := r
    rw [List.map,List.nodup_cons] at a
    rw [sense_mono]
    rcases List.mem_cons.mp m with eq|mem
    · cases eq
      rw [dot_fill _ u,sense_miss (bounded_tail b) u w a.1,mul1,add0]
    have q := b j d List.mem_cons_self
    have g := fill_size p u
    have z : dotPair j (fillThree p) = 0 := by
      apply Classical.byContradiction
      intro ne
      have y := fill_inj u q.1 (dot_exact _ _ (by omega) ne)
      exact a.1 (y ▸ List.mem_map.mpr ⟨(p,c),mem,rfl⟩)
    rw [z,mul0,zero_add,ih a.2 (bounded_tail b) mem]

end Xinghan.Marked
