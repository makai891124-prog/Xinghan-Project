import Std

/-!
# 十时刻圆上的局部整数提升

把一个三点 D 集平移到 {7,0,3}。与它相邻的 D 集有且只有一个中央点，
左右各至多一个点。缺项用 -1 记。下文只用间距、互斥和三时刻覆盖，
不建立任何着色或轨迹清单。
-/

namespace Xinghan.TenLocal

open Classical

def norm (z : Int) : Int := (z + 2) % 5 - 2

/-- 分母 1、2、3 对应模五逆元 1、3、2。 -/
def center (size sum : Int) : Int :=
  norm (if size = 1 then sum else if size = 2 then 3 * sum else 2 * sum)

noncomputable def weight (L R : Prop) (delta : Int) : Int :=
  if L ∧ R ∧ norm delta = 2 then -3
  else if L ∧ R ∧ norm delta = -2 then 3 else norm delta

structure Part where
  lo : Int
  mid : Int
  hi : Int

def Part.Valid (U : Part) : Prop :=
  4 ≤ U.mid ∧ U.mid ≤ 6 ∧
  (U.lo = -1 ∨ (1 ≤ U.lo ∧ U.lo ≤ 2 ∧ U.lo + 3 ≤ U.mid)) ∧
  (U.hi = -1 ∨ (8 ≤ U.hi ∧ U.hi ≤ 9 ∧ U.mid + 3 ≤ U.hi)) ∧
  (U.lo ≠ -1 → U.hi ≠ -1 → U.hi + 3 ≤ U.lo + 10)

def Part.site (U : Part) (z : Int) : Prop :=
  z = U.mid ∨ (U.lo ≠ -1 ∧ z = U.lo) ∨ (U.hi ≠ -1 ∧ z = U.hi)

def Part.size (U : Part) : Int :=
  1 + (if U.lo = -1 then 0 else 1) + (if U.hi = -1 then 0 else 1)

def Part.sum (U : Part) : Int :=
  U.mid + (if U.lo = -1 then 0 else U.lo) + (if U.hi = -1 then 0 else U.hi)

def Part.a (U : Part) : Int := center U.size U.sum

def Part.Long (U : Part) : Prop :=
  (U.lo ≠ -1 ∧ U.hi = -1 ∧ U.mid = U.lo + 4) ∨
  (U.lo = -1 ∧ U.hi ≠ -1 ∧ U.hi = U.mid + 4)

def Apart (U V : Part) : Prop := ∀ i : Int, U.site i → ¬ V.site i

def Cover (U V : Part) : Prop :=
  ∀ i : Int, 0 ≤ i → i < 10 → ∃ j : Int, i ≤ j ∧ j ≤ i + 2 ∧
    (U.site (j % 10) ∨ V.site (j % 10))

variable {U V : Part}

theorem norm_neg (z : Int) : norm (-z) = -norm z := by unfold norm; omega

theorem norm_range (z : Int) : -2 ≤ norm z ∧ norm z ≤ 2 := by unfold norm; omega

theorem norm_small {z : Int} (lo : -2 ≤ z) (hi : z ≤ 2) : norm z = z := by unfold norm; omega

theorem weight_neg (L R : Prop) (z : Int) : weight R L (-z) = -weight L R z := by
  rw [weight,weight,norm_neg]
  by_cases l : L <;> by_cases r : R <;> simp [l,r] <;> (repeat' split) <;> omega

theorem weight_reflect (L R : Prop) (z : Int) : weight L R (-z) = -weight L R z := by
  rw [weight_neg]
  have eq : weight R L z = weight L R z := by simp only [weight,and_left_comm]
  rw [eq]

theorem Part.range (U : Part) : -2 ≤ U.a ∧ U.a ≤ 2 := norm_range _

theorem Apart.reverse (h : Apart U V) : Apart V U := fun i v u => h i u v

theorem Cover.reverse (h : Cover U V) : Cover V U := by
  intro i lo hi
  obtain ⟨j,m,n,v⟩ := h i lo hi
  exact ⟨j,m,n,v.symm⟩

def revPt (z : Int) : Int := if z = -1 then -1 else 10 - z

def Part.rev (U : Part) : Part := ⟨revPt U.hi,10 - U.mid,revPt U.lo⟩

theorem Part.Valid.rev (h : U.Valid) : U.rev.Valid := by
  simp only [Part.Valid,Part.rev,revPt] at *
  (repeat' split) <;> omega

theorem Part.rev_site (h : U.Valid) (i : Int) : U.rev.site i ↔ U.site (10 - i) := by
  simp only [Part.site,Part.rev,revPt]
  unfold Part.Valid at h
  (repeat' split) <;> omega

theorem Part.rev_long (h : U.Valid) : U.rev.Long ↔ U.Long := by
  simp only [Part.Long,Part.rev,revPt]
  unfold Part.Valid at h
  (repeat' split) <;> omega

theorem Part.rev_a (h : U.Valid) : U.rev.a = -U.a := by
  unfold Part.Valid at h
  have l : 10 - U.lo ≠ -1 := by omega
  have r : 10 - U.hi ≠ -1 := by omega
  by_cases a : U.lo = -1 <;> by_cases b : U.hi = -1 <;>
    simp [Part.a,center,Part.size,Part.sum,Part.rev,revPt,norm,a,b,l,r] <;> omega

theorem Apart.rev (h : Apart U V) (hu : U.Valid) (hv : V.Valid) : Apart U.rev V.rev := by
  intro i a b
  exact h _ ((Part.rev_site hu i).mp a) ((Part.rev_site hv i).mp b)

end Xinghan.TenLocal
