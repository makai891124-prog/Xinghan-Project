import FifteenPortsFilter

/-!
连通时若端口的方向读数隔离一条整体换色轨道，三个循环实现不会相消。只用一份输入标定方向，求和仍覆盖同名实边的所有赋值。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}

open Diamond
variable [DecidableEq E]

def signal (f : List (Star E)) (l : List (Pair E)) (x y : E → P) : Q :=
  keep l x y * test f y

def star (f : List (Star E)) (x : E → P) (j : P) : (E → P) → Q :=
  spike (names f) (offset x j)

def tri (f : List (Star E)) (x y : E → P) :=
  star f x .z y + star f x .a y + star f x .b y

theorem in_names : e∈names f ↔ e∈edges f := mem_dedup ..

theorem star_on (w : Along f x y j) : star f x j y=1 :=
  spike_hit (fun _ m => w _ (in_names.mp m))

theorem star_off (w : ¬Along f x y j) : star f x j y=0 := by
  apply Classical.byContradiction
  intro h
  have a := spike_case (names f) (offset x j) y h
  exact w (fun _ m => a _ (in_names.mpr m))

omit [DecidableEq E] in
theorem once (m : e ∈ edges f) (u : Along f x y i) (v : Along f x y j) : i=j := by
  have t : i + x e=j + x e := (u _ m).symm.trans (v _ m)
  revert t; cases i <;> cases j <;> cases x e <;> decide

theorem one_on (m : e∈edges f) (u : Along f x y j) : tri f x y=1 := by
  have alt (i : P) (h : i≠j) : star f x i y=0 :=
    star_off (fun t => h (once m t u))
  unfold tri
  cases j with
  | z => rw [star_on u,alt .a (by decide),alt .b (by decide),add0,add0]
  | a => rw [star_on u,alt .z (by decide),alt .b (by decide),zero_add,add0]
  | b => rw [star_on u,alt .z (by decide),alt .a (by decide),zero_add,zero_add]

theorem three_on (m : e∈edges f) (v : ok f l) (p : Proper f x)
    (u : Isolates f l x) (z : glue l=.z) :
    signal f l x=fun y => exp (amplitude l x) * tri f x y := by
  funext y
  by_cases h : ∃ j,Along f x y j
  · obtain ⟨j,a⟩ := h
    rw [signal,eq_angle v a z,test_ok _ _ (along_law p a),one_on m a]
  have t (j : P) : star f x j y=0 := star_off (fun b => h ⟨j,b⟩)
  rw [tri,t,t,t,zero_add,zero_add,mul0,signal]
  by_cases c : Proper f y
  · rw [closes (fun w => h (u y c w)),zero_mul]
  rw [test_bad _ _ c,mul0]

theorem three_sum (f : List (Star E)) (x : E → P) : read (names f) (tri f x) bare=1 := by
  have h (j : P) : read (names f) (star f x j) bare=1 := by
    rw [star,hit_weight (names_nodup f),weight_bare]
  show read _ (fun y => star f x .z y + star f x .a y + star f x .b y) _ = _
  rw [read_add,read_add,h,h,h,doubleQ,zero_add]

theorem isolated_value (m : e∈edges f) (v : ok f l) (p : Proper f x)
    (u : Isolates f l x) (z : glue l=.z) :
    read (names f) (signal f l x) bare=exp (amplitude l x) := by
  rw [three_on m v p u z,read_scale,three_sum,mul1]

end Xinghan.Marked.Ports
