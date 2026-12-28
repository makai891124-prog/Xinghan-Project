import FifteenFrameBlocks

/-!
把距离界还原为实物答卷的唯一辨认。全程任意 e 次错报，预先安排的任一问卷都必需且可达到同一预算。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Compass
open Q Edge
variable {n : Nat}

def misses (x : State n) : List (Query n) → List Bool → Nat
  | q::s,b::r => cost (read x q) b+misses x s r
  | _,_ => 0

def Unique (e : Nat) (s : List (Query n)) :=
  ∀ x y r, r.length=s.length → misses x s r≤e → misses y s r≤e → x=y

theorem interval_cost {x y : State n} {s r} (k : List.length r=List.length s) :
    dist x y s ≤ misses x s r + misses y s r := by
  induction s generalizing r with
  | nil => exact Nat.zero_le _
  | cons q s ih =>
    cases r with
    | nil => simp at k
    | cons b r =>
      have h := ih (r:=r) (by simpa using k)
      have g : ∀ x y b, cost x y ≤ cost x b+cost y b := by decide
      have d := g (read x q) (read y q) b
      simp only [dist,misses];omega

theorem overlap {x y : State n} {s : List (Query n)} {i k} (h : dist x y s≤i+k) :
    ∃ r : List Bool, r.length=s.length ∧ misses x s r≤i ∧ misses y s r≤k := by
  induction s generalizing i k with
  | nil => exact ⟨[],rfl,Nat.zero_le _,Nat.zero_le _⟩
  | cons q s ih =>
    rw [dist] at h
    by_cases f : read x q=read y q
    · obtain ⟨r,l,a,b⟩ := ih (i:=i) (k:=k) (by omega)
      exact ⟨read y q::r,by simp [l],by simpa [misses,cost,f],by simpa [misses,cost]⟩
    have p : cost (read x q) (read y q)=1 ∧ cost (read y q) (read x q)=1 := by
      generalize read x q=b at *
      generalize read y q=c at *
      cases b <;> cases c <;> first | decide | contradiction
    by_cases u : 0<i
    · obtain ⟨r,l,a,b⟩ := ih (i:=i-1) (k:=k) (by omega)
      exact ⟨read y q::r,by simp [l],by rw [misses,p.1];omega,by simpa [misses,cost]⟩
    obtain ⟨r,l,a,b⟩ := ih (i:=i) (k:=k-1) (by omega)
    exact ⟨read x q::r,by simp [l],by simpa [misses,cost],by rw [misses,p.2];omega⟩

theorem safe_iff (e : Nat) (s : List (Query n)) : Unique e s ↔ Safe (2*e+1) s := by
  constructor
  · intro a x y u
    apply Nat.le_of_not_gt
    intro k
    obtain ⟨r,l,h,g⟩ := overlap (x:=x) (y:=y) (s:=s) (i:=e) (k:=e) (by omega)
    exact u (a x y r l h g)
  intro a x y r h g p
  apply Classical.byContradiction
  intro ne
  have t := interval_cost (x:=x) (y:=y) h
  have k := a _ _ ne
  omega

theorem fixed_exact (g : 0<n) (e t : Nat) :
    (∃ s : List (Query n), Unique e s ∧ s.length≤t) ↔ fee n e≤t := by
  simp only [safe_iff,budget g]

theorem fixed_achieved (g : 0<n) (e : Nat) :
    Unique e (plan n e) ∧ (plan n e).length=fee n e :=
  ⟨(safe_iff _ _).mpr (plan_safe g e),plan_cost _ _⟩

theorem six :
    strategy 6 9 ∧ ¬strategy 6 8 ∧
    (fee 6 0=20 ∧ fee 6 1=44 ∧ fee 6 2=71) := by
  refine ⟨adaptive,fun h => ?_,by decide⟩
  have x := adaptive_need h
  omega

end Xinghan.Marked.Contact.Span.Echo.Compass
