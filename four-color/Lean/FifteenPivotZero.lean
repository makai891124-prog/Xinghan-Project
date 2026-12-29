import FifteenPivotHits

/-!
先读没有点的变量，然后在剩下的列上运行二元消元。sweep 的返回值只在以下前提下使用。
-/
namespace Xinghan.Marked.Pivot

open Q

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}

omit [DecidableEq S] in
theorem scarce (l : List (List S)) (h : l.length < 2) (c : S → P) : weigh 0 l c = 0 := by
  match l with
  | [] => rfl
  | [p] =>
    simp only [weigh,exposed,mul1]
    rcases wire p c with _|(_|_|_) <;> rfl
  | _::_::_ => simp at h; omega

theorem no_square (c : Clean ls) (k : d x = 0)
    (v : (isolate x ls).1.length < 2) (s : List S) : doubled (x::s) ls d = 0 := by
  rw [doubled,read,read_factor]
  have z (a : S → P) : step (cupShift d x)
      (gates ls (put x .z a)) (gates ls (put x .a a)) (gates ls (put x .b a)) = 0 := by
    simp only [isolate_gates _ _ c,step_scale,cupShift,k]
    change gates _ a * weigh 0 (isolate x ls).1 a = 0
    rw [scarce _ v,mul0]
  simp only [z,read_zero]

theorem take_square (c : Clean ls) (e : degreeZero (x::s) ls d) (k : d x = 0)
    (m : removeSeed x ls = some (0,gs)) :
    doubled (x::s) ls d = doubled s gs d ∧ degreeZero s gs d := by
  obtain ⟨a,b⟩ := remove_sound c m s d k
  rw [degreeZero,timesUsed,k,List.length_cons] at e
  exact ⟨b,by rw [degreeZero]; omega⟩

def sweep (d : S → Nat) (s : List S) : List S → List (List S) → Q
  | [], ls => binary d s ls
  | x::t, ls =>
    match (isolate x ls).1 with
    | [_,_] => sweep d s t (isolate x ls).2
    | [a,b,c] => sweep d s t (cancelSeeds (a++b++c)::(isolate x ls).2)
    | _ => 0

def Safe : List S → List (List S) → Prop
  | [], _ => True
  | x::t, ls =>
    match (isolate x ls).1 with
    | [] | [_] => True
    | [_,_] => Safe t (isolate x ls).2
    | [a,b,c] => Safe t (cancelSeeds (a++b++c)::(isolate x ls).2)
    | _ => False

theorem ready_safe (n : t.Nodup) (b : Ready t ls) : Safe t ls := by
  induction t generalizing ls with
  | nil => exact True.intro
  | cons x t ih =>
    obtain ⟨f,q⟩ := List.nodup_cons.mp n
    rw [Safe]
    match a : (isolate x ls).1 with
    | [] | [_] => exact True.intro
    | [_,_] => exact ih q (after_two b f)
    | [u,v,w] => exact ih q (after_three b f a)
    | _::_::_::_::_ =>
      have h := b x List.mem_cons_self
      rw [← hits_left,a] at h
      simp at h

theorem sweep_dynamic (n : (t++s).Nodup) (c : Clean ls) (u : used (t++s) ls)
    (ready : Safe t ls) (zero : ∀ i ∈ t, d i = 0)
    (pos : ∀ i ∈ s, 0 < d i) (cap : ∀ i ∈ s, d i ≤ 2)
    (e : degreeZero (t++s) ls d) : doubled (t++s) ls d = sweep d s t ls := by
  induction t generalizing ls with
  | nil => exact binary_correct n c u pos cap e
  | cons x t ih =>
    rw [List.cons_append] at n u e ⊢
    have k := zero x List.mem_cons_self
    have z : ∀ i ∈ t, d i = 0 := fun i h => zero _ (List.mem_cons_of_mem _ h)
    obtain ⟨_,b⟩ := List.nodup_cons.mp n
    rw [Safe] at ready
    obtain ⟨w,v⟩ := split_used c u
    have sc := (split_clean c x).2
    rw [sweep]
    match a : (isolate x ls).1 with
    | [] | [_] => exact no_square c k (by rw [a]; simp) _
    | [l,m] =>
      have drop : removeSeed x ls = some (0,(isolate x ls).2) := by
        rw [removeSeed,a]; rfl
      obtain ⟨q,r⟩ := take_square c e k drop
      rw [a] at ready
      exact q.trans (ih b sc v ready z r)
    | [l,m,p] =>
      have drop : removeSeed x ls =
          some (0,cancelSeeds (l++m++p)::(isolate x ls).2) := by
        rw [removeSeed,a]; rfl
      rw [a] at w ready
      obtain ⟨q,r⟩ := take_square c e k drop
      exact q.trans (ih b (join_clean _ sc) (join_used w v) ready z r)
    | _::_::_::_::_ => rw [a] at ready; contradiction

theorem sweep_correct (n : (t++s).Nodup) (c : Clean ls) (u : used (t++s) ls)
    (ready : Ready t ls) (zero : ∀ i ∈ t, d i = 0)
    (pos : ∀ i ∈ s, 0 < d i) (cap : ∀ i ∈ s, d i ≤ 2)
    (e : degreeZero (t++s) ls d) : doubled (t++s) ls d = sweep d s t ls :=
  sweep_dynamic n c u (ready_safe (List.pairwise_append.mp n).1 ready) zero pos cap e

end Xinghan.Marked.Pivot
