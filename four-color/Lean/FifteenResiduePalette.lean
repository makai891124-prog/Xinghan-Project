import FifteenResidueIdentity

/-!
自由坐标的异或式仍属于同一组四个根。逐件数颜色重数，直接得到幂乘积。退化的零标签独立处理。
-/
namespace Xinghan.Marked.Residue
open Lean.Grind
variable {n : Nat} {K : Type} [Field K] [IsCharP K 2]

def admits (x y z : K) := z=0 ∨ z=x ∨ z=y ∨ z=x+y
theorem closed {x y a b : K} (h : admits x y a) (q : admits x y b) :
    admits x y (a+b) := by
  unfold admits at *;grind

theorem label_in {x y : K} {u : Fin n → K} (p : onGrid x y u) (e : Row n) :
    admits x y (read u e) := by
  induction e with
  | nil => exact .inl rfl
  | cons i e ih =>
    have h := p i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    exact closed h ih

theorem distinct_roots {x y : K} (h : delta x y≠0) :
    x≠y ∧ x≠x+y ∧ y≠x+y := by
  have := nonzero _ _ h;grind

variable [DecidableEq K]

def counts (x y : K) (v : List K) : Counts := ⟨v.count x,v.count y,v.count (x+y)⟩

theorem multiset {x y : K} (h : delta x y≠0) (u : Fin n → K) (v : List (Row n))
    (p : onGrid x y u) :
    if (0:K)∈v.map (read u) then factorValue 0 u v=0
    else factorValue 0 u v=powers x y (counts x y (v.map (read u))) := by
  obtain ⟨a,b,c⟩ := nonzero _ _ h
  obtain ⟨f,g,k⟩ := distinct_roots h
  induction v with
  | nil => simp [factorValue,powers,counts,Semiring.pow_zero,Semiring.one_mul]
  | cons e v ih =>
    rw [factorValue,List.map_cons]
    by_cases z : (0:K)∈v.map (read u)
    · rw [ite_eq_left z] at ih
      simp [z,ih,Semiring.mul_zero]
    rw [ite_eq_right z] at ih
    rw [ih]
    rcases label_in p e with e|e|e|e
    · simp [e,Semiring.add_zero,Semiring.zero_mul]
    all_goals
      simp [e,z,Ne.symm a,Ne.symm b,Ne.symm c,counts,powers,
        f,g,k,Ne.symm f,Ne.symm g,Ne.symm k,Semiring.pow_succ] <;> grind


def halfEuler (r : Nat) (m : Counts) : Euler :=
  ⟨((r:Int)-m.a)/2,((r:Int)-m.b)/2,((r:Int)-m.c)/2⟩

def evenDeficit (r : Nat) (m : Counts) :=
  ((r:Int)-m.a)%2=0 ∧ ((r:Int)-m.b)%2=0 ∧ ((r:Int)-m.c)%2=0

theorem split_count {r m} (h : evenDeficit r m) : balanced r m (halfEuler r m) := by
  unfold evenDeficit at h
  simp only [balanced,halfEuler];omega

def integerSurfaces (x y : K) (r : Nat) (v : List (Row n)) :=
  ∀ u, onGrid x y u → (0:K)∉v.map (read u) → evenDeficit r (counts x y (v.map (read u)))

def weight (x y : K) (r : Nat) (v : List (Row n)) (u : Fin n → K) :=
  if (0:K)∈v.map (read u) then 0 else inverse x y (halfEuler r (counts x y (v.map (read u))))

theorem agrees {x y : K} {r} {v : List (Row n)}
    (h : delta x y≠0) (e : integerSurfaces x y r v) :
    PowerLaw x y r v (weight x y r v) := by
  intro u p
  have z := multiset h u v p
  unfold weight
  by_cases q : (0:K) ∈ v.map (read u)
  · rw [ite_eq_left q] at z ⊢
    exact .inl ⟨z,rfl⟩
  rw [ite_eq_right q] at z ⊢
  exact .inr ⟨_,_,split_count (e _ p q),z,rfl⟩

theorem unpinned {x y : K} {r k} {v : List (Row n)}
    (h : delta x y≠0) (e : integerSurfaces x y r v) (index : n+k=r)
    (s : K) (m : List (Row n)) :
    top (quad x y) (delta x y) (payload s v m) =
      delta x y^k * (evaluation x y s (weight x y r v) m)^2 :=
  rank_identity h (agrees h e) index s m

end Xinghan.Marked.Residue
