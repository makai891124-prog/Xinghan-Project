import FifteenPivotReduce

/-!
把输入分为三种。外层 none 表示缺少条件。内层 none 严格排除这份留空表。最里层给出逐盘点数。
-/
namespace Xinghan.Marked.Pivot

open Q

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}

def within : List S → List (List S) → Bool
  | [], _ => true
  | x::t, ls =>
    match (isolate x ls).1 with
    | [] | [_] => true
    | [_,_] => within t (isolate x ls).2
    | [a,b,c] => within t (cancelSeeds (a++b++c)::(isolate x ls).2)
    | _ => false

theorem within_iff (t : List S) (ls : List (List S)) : within t ls = true ↔ Safe t ls := by
  induction t generalizing ls with
  | nil => exact iff_true_intro rfl
  | cons x t ih =>
    rw [within,Safe]
    match (isolate x ls).1 with
    | [_,_] => exact ih _
    | [a,b,c] => exact ih _
    | [] | [_] | _::_::_::_::_ => simp

def valid (t s : List S) (ls : List (List S)) :=
  decide (t++s).Nodup && ls.all (fun r => decide r.Nodup) &&
  ls.all (fun r => r.all (fun i => decide (i ∈ t++s))) && within t ls

theorem valid_iff : valid t s ls = true ↔ Setup t s ls := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,within_iff,Setup,Clean,
    used,and_assoc]

/-- Outer none means unsupported. Inner none means impossible with these empty disks. -/
def control (t s : List S) (ls : List (List S)) : Option (Option (S → Nat)) :=
  if valid t s ls then some (choose t s ls) else none

theorem control_out : control t s ls = none ↔ ¬ Setup t s ls := by
  rw [control]
  split
  next h => simp [valid_iff.mp h]
  next h => simp [show ¬ Setup t s ls from fun p => h (valid_iff.mpr p)]

theorem control_no : control t s ls = some none ↔
    Setup t s ls ∧ ¬∃ d, Available t s ls d := by
  rw [control]
  by_cases h : Setup t s ls
  · rw [ite_eq_left (valid_iff.mpr h),Option.some.injEq,← choose_iff h]
    cases choose t s ls <;> simp [h]
  rw [ite_eq_right (fun k => h (valid_iff.mp k))]
  simp [h]

theorem control_yes : (∃ d, control t s ls = some (some d)) ↔
    Setup t s ls ∧ ∃ d, Available t s ls d := by
  rw [control]
  by_cases h : Setup t s ls
  · rw [ite_eq_left (valid_iff.mpr h),← choose_iff h]
    simp [h]
  rw [ite_eq_right (fun k => h (valid_iff.mp k))]
  simp [h]

theorem control_sound (a : control t s ls = some (some d)) : Available t s ls d := by
  rw [control] at a
  split at a
  next k => exact choose_sound (valid_iff.mp k) (Option.some.inj a)
  contradiction

theorem certified {E : Type} {fs : List (Star E)} {label : E → List S}
    (k : fits fs label ls = true) (a : control t s ls = some (some d)) :
    (∀ i ∈ t, d i = 0) ∧ (∀ i ∈ s, 0 < d i ∧ d i ≤ 2) ∧
      LiveFilm (t++s) ls d ∧ coefficient (t++s) ls d = 1 ∧ ∃ c, Proper fs c := by
  obtain ⟨z,p,l⟩ := control_sound a
  obtain ⟨n,u,e,h⟩ := l
  obtain ⟨_,j⟩ := nonzero_gates _ _ _ (show doubled _ _ d ≠ 0 by rw [h]; exact one_nz)
  exact ⟨z,p,⟨n,u,e,h⟩,(closed_coefficient _ n _ u d e).symm.trans h,_,fits_proper k j⟩


def testPlan (t s : List S) (ls : List (List S)) (d : S → Nat) :=
  valid t s ls && t.all (fun i => decide (d i = 0)) &&
  s.all (fun i => decide (0 < d i ∧ d i ≤ 2)) &&
  decide (timesUsed (t++s) d + ls.length = 2*(t++s).length) &&
  decide (sweep d s t ls = 1)

theorem test_iff :
    testPlan t s ls d = true ↔ Setup t s ls ∧ Available t s ls d := by
  simp only [testPlan,Bool.and_eq_true,valid_iff,List.all_eq_true,decide_eq_true_eq,and_assoc]
  constructor
  · rintro ⟨a,z,p,k,j⟩
    obtain ⟨n,c,u,w⟩ := a
    have v := sweep_dynamic n c u w z (fun i g => (p i g).1) (fun i g => (p i g).2) k
    exact ⟨⟨n,c,u,w⟩,z,p,n,u,k,v.trans j⟩
  rintro ⟨a,z,p,_,_,e,j⟩
  refine ⟨a,z,p,e,?_⟩
  obtain ⟨n,c,u,w⟩ := a
  rw [← sweep_dynamic n c u w z (fun i g => (p i g).1) (fun i g => (p i g).2) e,j]

theorem fixed_cert {E : Type} {fs : List (Star E)} {label : E → List S}
    (k : fits fs label ls = true) (a : testPlan t s ls d = true) :
    LiveFilm (t++s) ls d ∧ ∃ c, Proper fs c := by
  have f := (test_iff.mp a).2.2.2
  obtain ⟨_,j⟩ := nonzero_gates _ _ d (show doubled (t++s) ls d ≠ 0 by
    rw [f.2.2.2]; exact one_nz)
  exact ⟨f,_,fits_proper k j⟩

end Xinghan.Marked.Pivot
