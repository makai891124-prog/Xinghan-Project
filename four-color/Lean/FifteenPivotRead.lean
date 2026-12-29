import FifteenPivotZero

/-!
任给点位，先核实前提再计算。none 表示超出本算法的适用范围。
-/
namespace Xinghan.Marked.Pivot

open Q

variable {S : Type} [DecidableEq S]
variable {x y : S} {l k s t : List S} {ls gs : List (List S)} {d : S → Nat}

def Supported (s : List S) (ls : List (List S)) (d : S → Nat) :=
  s.Nodup ∧ Clean ls ∧ used s ls ∧ degreeZero s ls d ∧
  (∀ i ∈ s, d i ≤ 2) ∧ (∀ i ∈ s, d i = 0 → hits i ls ≤ 3)

def accepts (s : List S) (ls : List (List S)) (d : S → Nat) :=
  decide s.Nodup && ls.all (fun r => decide r.Nodup) &&
  ls.all (fun r => r.all (fun i => decide (i ∈ s))) &&
  decide (timesUsed s d + ls.length = 2*s.length) &&
  s.all (fun i => decide (d i ≤ 2)) &&
  s.all (fun i => decide (d i = 0 → hits i ls ≤ 3))

theorem accepts_iff (s : List S) (ls : List (List S)) (d : S → Nat) :
    accepts s ls d = true ↔ Supported s ls d := by
  simp only [accepts,Supported,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Clean,used,
    degreeZero,and_assoc]

def solve (s : List S) (ls : List (List S)) (d : S → Nat) :=
  sweep d (s.filter (fun i => !decide (d i = 0))) (s.filter (fun i => decide (d i = 0))) ls

def checked (s : List S) (ls : List (List S)) (d : S → Nat) : Option Q :=
  if accepts s ls d then some (solve s ls d) else none

theorem solve_correct (h : Supported s ls d) : solve s ls d = doubled s ls d := by
  obtain ⟨n,c,u,a,b,k⟩ := h
  let test := fun i => decide (d i = 0)
  have p := List.filter_append_perm test s
  have g : degreeZero (s.filter test ++ s.filter (fun i => !test i)) ls d := by
    rw [degreeZero,Twig.weight_perm p,p.length_eq]
    exact a
  have z : ∀ i ∈ s.filter test, d i = 0 :=
    fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  have f : ∀ i ∈ s.filter (fun i => !test i), 0 < d i := by
    intro i m
    have r := (List.mem_filter.mp m).2
    simp [test] at r
    omega
  have j : Ready (s.filter test) ls :=
    fun _ m => k _ (List.mem_filter.mp m).1 (z _ m)
  have e := sweep_correct (p.symm.nodup n) c
    (fun _ m i v => p.symm.subset (u _ m i v)) j z f
    (fun _ m => b _ (List.mem_filter.mp m).1) g
  rw [doubled,Twig.read_perm p] at e
  exact e.symm

theorem checked_iff {v : Q} :
    checked s ls d = some v ↔ Supported s ls d ∧ doubled s ls d = v := by
  rw [checked]
  split
  next h =>
    have p := (accepts_iff _ _ _).mp h
    simp only [p,solve_correct p,Option.some.injEq,true_and]
  next h => simp [show ¬Supported s ls d from fun u => h ((accepts_iff s ls d).mpr u)]

theorem checked_none : checked s ls d = none ↔ ¬ Supported s ls d := by
  rw [checked]
  split
  next h => simp [(accepts_iff _ _ _).mp h]
  next h => simp [show ¬Supported s ls d from fun u => h ((accepts_iff s ls d).mpr u)]

theorem checked_one {E : Type} {fs : List (Star E)} {label : E → List S}
    (k : fits fs label ls = true) (a : checked s ls d = some 1) :
    LiveFilm s ls d ∧ coefficient s ls d = 1 ∧ ∃ c, Proper fs c := by
  obtain ⟨⟨n,_,u,e,_⟩,t⟩ := checked_iff.mp a
  obtain ⟨_,h⟩ := nonzero_gates s ls d (by rw [t]; exact one_nz)
  exact ⟨⟨n,u,e,t⟩,(closed_coefficient _ n _ u _ e).symm.trans t,_,fits_proper k h⟩

end Xinghan.Marked.Pivot
