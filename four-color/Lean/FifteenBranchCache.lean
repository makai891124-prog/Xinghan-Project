import FifteenBranchTag

/-!
用一棵三叉树缓存截面的全部读数，查询时只走一条分支。
当前行在选中的列已经为零时可以继续用原有的树。两种操作都保持每个读数。
-/
namespace Xinghan.Marked.Branch

open Q

variable {E : Type} [DecidableEq E] {p q : List (Op E)} {x : E} {v : Star E}
  {d b : E → P} {f : Row E → Q} {ρ : Row E}
variable {s : List E} {D : Type} {rows : List (Entry D (E → P))} {c : E → P}

inductive Table (E : Type)
  | cell (u : Q)
  | node (x : E) (z a b : Table E)

def takeAt : Table E → Row E
  | .cell v, _ => v
  | .node x z a b, c =>
    match c x with
    | .z => takeAt z c
    | .a => takeAt a c
    | .b => takeAt b c

def store : List E → Row E → Table E
  | [], r => .cell (r bare)
  | x::s, r => .node x
      (store s (fun c => r (put x .z c)))
      (store s (fun c => r (put x .a c)))
      (store s (fun c => r (put x .b c)))

def cache (s : List E) (r : Row E) : Row E := takeAt (store s r)

theorem lookup (s : List E) (r : Row E) (c : E → P) :
    takeAt (store s r) c = r (mask s c) := by
  induction s generalizing r with
  | nil =>
    have z : mask [] c = bare := by funext x; simp [mask,bare]
    rw [z]; rfl
  | cons x s ih =>
    rw [store,takeAt,mask_cons]
    cases c x <;> simp only [ih]

theorem exact_cache (h : Sees s ρ) : cache s ρ = ρ := by
  funext c
  rw [cache,lookup]
  exact h _ _ (by intro x m; simp [mask,m])

omit [DecidableEq E] in
theorem local_reduction {a b : Entry D (E → P)} (ha : Sees s a.row) (hb : Sees s b.row)
    (c : E → P) : Sees s (reduce c a b).row := by
  intro u v h
  simp only [reduce,ha u v h,hb u v h]

/-- Pass a concrete ternary tree to a non-inlined constructor. With a bare
    partially applied function the evaluator could instead rebuild the table
    inside each query. -/
@[noinline] def frozen (tag : D) (cost : Nat) (t : Table E) : Entry D (E → P) :=
  ⟨tag,cost,takeAt t⟩

theorem frozen_cache (tag : D) (cost : Nat) (s : List E) (r : Row E) :
    frozen tag cost (store s r) = ⟨tag,cost,cache s r⟩ := rfl

/-- Keep a row intact if the new pivot is already zero there.
    Otherwise materialize the new row before the next step. -/
def subtract (s : List E) (c : E → P) (a b : Entry D (E → P)) :=
  if b.row c = 0 then b
  else
    let w := b.row c * inv (a.row c)
    frozen b.tag b.cost (store s (fun y => b.row y + w * a.row y))

theorem sub_eq {a b : Entry D (E → P)} (ha : Sees s a.row) (hb : Sees s b.row)
    (c : E → P) : subtract s c a b = reduce c a b := by
  rw [subtract]
  split
  next h => simp only [reduce,h,zero_mul,add0]
  next =>
    have t := exact_cache (local_reduction ha hb c)
    unfold reduce at t
    simp only at t
    dsimp only
    rw [frozen_cache,t]
    rfl

end Xinghan.Marked.Branch
