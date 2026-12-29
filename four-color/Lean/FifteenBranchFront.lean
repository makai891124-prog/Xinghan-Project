import FifteenBranchScore

/-!
只看已经出现但还没封上的边。同一截面上仅需列出这些边的赋值。
每一步留下的真实标签数至多为三的截面大小次方。没有断言所有图都有窄截面。
-/
namespace Xinghan.Marked.Branch

open Q

variable {E : Type} [DecidableEq E] {p q : List (Op E)} {x : E} {v : Star E}
  {d b : E → P} {f : Row E → Q} {ρ : Row E}

def move : Op E → List E → List E
  | .gate (a,b,c), s => dedup (a :: b :: c :: s)
  | .close y, s => s.filter (fun x => decide (x ≠ y))

def cut : List (Op E) → List E → List E
  | [], s => s
  | a :: p, s => cut p (move a s)

def front (p : List (Op E)) := cut p []

def Sees (s : List E) (r : Row E) : Prop :=
  ∀ c t, (∀ e ∈ s, c e = t e) → r c = r t

theorem single (a : Op E) (d : E → P) {s : List E} (h : Sees s ρ) :
    Sees (move a s) (applyOp a d ρ) := by
  intro c t agree
  cases a with
  | gate v =>
    obtain ⟨x,y,z⟩ := v
    have ax : c x = t x := agree _ (by simp [move])
    have ay : c y = t y := agree _ (by simp [move])
    have az : c z = t z := agree _ (by simp [move])
    have old : ρ c = ρ t := h c t (by intro i m; exact agree i (by simp [move,m]))
    simp only [applyOp,test,List.all_cons,List.all_nil,ax,ay,az,old]
    rfl
  | close x =>
    have eq : ∀ i, ρ (put x i c) = ρ (put x i t) := by
      intro i
      apply h
      intro y m
      by_cases hx : y=x
      · subst y; rw [put_at,put_at]
      rw [put_off hx,put_off hx,agree y (by simp [move,m,hx])]
    simp only [applyOp,eq]

theorem through (p : List (Op E)) (d : E → P) {s : List E} (h : Sees s ρ) :
    Sees (cut p s) (run p d ρ) := by
  induction p generalizing ρ s with
  | nil => exact h
  | cons a p ih => exact ih (single a d h)

theorem locality (p : List (Op E)) (d : E → P) :
    Sees (front p) (current p d) :=
  through p d (fun _ _ _ => rfl)

def candidate (p : List (Op E)) (d : E → P) : Entry (E → P) (E → P) :=
  ⟨d,mass (closed p) d,current p d⟩

def select (p : List (Op E)) (tags : List (E → P)) :=
  prune (pool (front p)) (tags.map (candidate p))

theorem all_columns (p : List (Op E)) (tags : List (E → P)) :
    CoversRows (pool (front p)) (tags.map (candidate p)) := by
  intro c
  refine .inr ⟨_,pool_complete _ c,?_⟩
  intro e m
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp m
  exact locality p d _ _ (by intro x hx; simp [mask,hx])

theorem length_pool (s : List E) : (pool s).length = 3 ^ s.length := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    simp only [pool,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

theorem width_bound (p : List (Op E)) (tags : List (E → P)) :
    (select p tags).length ≤ 3 ^ (front p).length := by
  rw [← length_pool]
  exact small _ _

end Xinghan.Marked.Branch
