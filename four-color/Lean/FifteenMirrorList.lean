import FifteenMirrorTree

/-!
固定清单中九个单项试问一定足够。失去任一对角单项都会把空段和相应的两路恒等作用混淆。
-/
namespace Xinghan.Marked.Mirror

open Q

variable {i j k x y t : P} {s r u v w : List P}

variable {L : List Mark} {d e q : Mark}

def Fixed (L : List Mark) := ∀ d e, (∀ q∈L, query d q=query e q) → d=e

def nine : List Mark :=
  [.one .z .z,.one .a .a,.one .b .b,.one .a .z,.one .z .a,
    .one .z .b,.one .b .z,.one .a .b,.one .b .a]

theorem nine_ok : Fixed nine := by
  intro d e h
  have test (x y : P) : act d x=some y ↔ act e x=some y := by
    rw [←as_path,←as_path]
    have u : Mark.one y x∈nine := by cases x <;> cases y <;> decide
    exact iff_of_eq (congrArg (fun t => t=true) (h _ u))
  apply unique
  funext x
  cases a : act d x with
  | none =>
    cases b : act e x with
    | none => rfl
    | some i => exact a.symm.trans ((test _ _).mpr b)
  | some i => exact ((test _ _).mp a).symm

theorem separate_by (h : Fixed L) (u : d≠e) :
    ∃ q∈L, query d q≠query e q := by
  apply Classical.byContradiction
  intro k
  exact u (h _ _ (fun q t => Classical.byContradiction (fun m => k ⟨q,t,m⟩)))

theorem diagonal_only (h : query .unit q≠query (.two i false) q) : q=.one i i := by
  cases q with
  | unit | void => cases i <;> exact False.elim (h rfl)
  | two j p => cases p <;> cases i <;> cases j <;> exact False.elim (h rfl)
  | one j k =>
    change Bin .unit k j ≠ Bin (.two i false) k j at h
    by_cases a : k=i
    · subst k
      by_cases b : j=i
      · exact b ▸ rfl
      simp [Bin,act,Ne.symm b] at h
    simp [Bin,act,a] at h

theorem must_diag (h : Fixed L) (i : P) : Mark.one i i∈L := by
  obtain ⟨q,u,v⟩ := separate_by h (show Mark.unit≠.two i false by simp)
  exact (diagonal_only v) ▸ u

theorem method_swap (d q : Mark) : query d q=query q d := by
  apply Bool.eq_iff_iff.mpr
  rw [specification,specification]
  constructor <;> rintro ⟨i,j,a,b⟩ <;> exact ⟨j,i,b,a⟩

/-- Each off-diagonal question belongs to a unique unordered pair. -/
def tag : Mark → Option P
  | .two i true => some i
  | .one i j => if i=j then none else some (-(i+j))
  | _ => none

theorem tagged (u : x≠y) (h : query (.one x y) q=true) :
    tag q=some (-(x+y)) := by
  rw [method_swap] at h
  have t := (as_path (d:=q) (i:=y) (j:=x)).mp h
  cases q with
  | unit => simp [act,Ne.symm u] at t
  | void => cases t
  | two i p =>
    rcases (path_two ..).mp t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      cases p <;> cases i <;> first | rfl | exact False.elim (u rfl)
  | one i j =>
    change (if y=i then some j else none)=some x at t
    split at t
    · rename_i eq
      subst y
      cases t
      rw [tag,ite_eq_right (Ne.symm u),addp]
    cases t

end Xinghan.Marked.Mirror
