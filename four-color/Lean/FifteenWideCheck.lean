import FifteenWideMatch

/-!
无需输入着色。先核对相关行的分解，再核对给出的点表或自动补点。
-/
namespace Xinghan.Marked.Wide

open Q Pivot

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}

structure Layout (S : Type) where
  x : S
  q : List S
  a : List (List S)
  b : List (List S)
  h : List (List S)

def Layout.before (p : Layout S) := packet p.x p.q p.a p.b p.h

def Layout.after (p : Layout S) := shorter p.x p.q p.a p.b p.h

def checkRows (s : List S) (ls : List (List S)) :=
  ls.all (fun r => decide r.Nodup) && ls.all (fun r => r.all (fun i => decide (i ∈ s)))

theorem checkRows_iff : checkRows s ls = true ↔ Clean ls ∧ used s ls := by
  simp only [checkRows,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Clean,used]

def ready (le : S → S → Bool) (t s : List S) (ls : List (List S)) (p : Layout S) :=
  decide (t++p.x::s).Nodup && checkRows (t++p.x::s) ls &&
  checkRows s (p.q::p.a) && checkRows s p.b && checkRows (p.x::s) p.h &&
  match reduce t ls with
  | none => false
  | some r => same le r p.before

theorem ready_exact {le : S → S → Bool} {p : Layout S} (k : ready le t s ls p = true) :
    Exact (t++[p.x]) s ls p.after := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq,checkRows_iff] at k
  obtain ⟨⟨⟨⟨⟨n,⟨c,u⟩⟩,⟨ca,ua⟩⟩,⟨cb,ub⟩⟩,⟨ch,uh⟩⟩,j⟩ := k
  cases z : reduce t ls with
  | none => rw [z] at j; contradiction
  | some r =>
    rw [z] at j
    exact extend n c u z (packet_exact (le := le) (List.pairwise_append.mp n).2.1
      (reduced c u z).2.1 ua ub uh ca cb ch j)


variable {le : S → S → Bool} {p : Layout S}

def verify (le : S → S → Bool) (t s : List S) (ls : List (List S))
    (p : Layout S) (d : S → Nat) :=
  ready le t s ls p && (t++[p.x]).all (fun i => decide (d i = 0)) &&
  s.all (fun i => decide (0 < d i ∧ d i ≤ 2)) &&
  decide (timesUsed ((t++[p.x])++s) d + ls.length = 2*((t++[p.x])++s).length) &&
  decide (binary d s p.after = 1)

theorem verify_iff : verify le t s ls p d = true ↔
    ready le t s ls p = true ∧ Available (t++[p.x]) s ls d := by
  simp only [verify,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,and_assoc]
  constructor
  · rintro ⟨k,z,w,e,a⟩
    exact ⟨k,((ready_exact k).success z w e).mpr a⟩
  rintro ⟨k,v⟩
  exact ⟨k,v.1,v.2.1,v.2.2.2.2.1,((ready_exact k).success v.1 v.2.1 v.2.2.2.2.1).mp v⟩

def solve (le : S → S → Bool) (t s : List S) (ls : List (List S))
    (p : Layout S) : Option (Option (S → Nat)) :=
  if ready le t s ls p then
    if binary (fill s p.after) s p.after = 1 then some (some (fill s p.after))
    else some none
  else none

theorem solve_no :
    solve le t s ls p = some none ↔
    ready le t s ls p = true ∧ ¬∃ d, Available (t++[p.x]) s ls d := by
  by_cases k : ready le t s ls p = true
  · rw [← (ready_exact k).decide_exists,solve,ite_eq_left k]
    split <;> simp_all
  simp [solve,k]

theorem solve_yes :
    (∃ d, solve le t s ls p = some (some d)) ↔
    ready le t s ls p = true ∧ ∃ d, Available (t++[p.x]) s ls d := by
  by_cases k : ready le t s ls p = true
  · rw [← (ready_exact k).decide_exists,solve,ite_eq_left k]
    split <;> simp_all
  simp [solve,k]

theorem solve_sound (h : solve le t s ls p = some (some d)) :
    Available (t++[p.x]) s ls d := by
  rw [solve] at h
  split at h
  next k =>
    split at h
    next r =>
      obtain rfl := Option.some.inj (Option.some.inj h)
      have j := ready_exact k
      exact j.done (j.rank.mp (j.decide_exists.mp r))
    simp at h
  contradiction

theorem fixed {E : Type} {fs : List (Star E)} {label : E → List S}
    (k : fits fs label ls = true) (a : verify le t s ls p d = true) :
    LiveFilm ((t++[p.x])++s) ls d ∧ coefficient ((t++[p.x])++s) ls d = 1 ∧
    ∃ c, Proper fs c := by
  have f := (verify_iff.mp a).2.2.2
  obtain ⟨n,u,e,v⟩ := f
  obtain ⟨_,j⟩ := nonzero_gates _ _ d (show doubled ((t++[p.x])++s) ls d ≠ 0 by
    rw [v]; exact one_nz)
  exact ⟨⟨n,u,e,v⟩,(closed_coefficient _ n _ u d e).symm.trans v,_,fits_proper k j⟩

end Xinghan.Marked.Wide
