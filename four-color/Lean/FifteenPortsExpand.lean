import FifteenPortsOrbit

/-!
把带权的方向筛选逐个展开，每一项都真的在全图同名的实边上放点。正反两种端口中至少一种能在后续保持非零。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}

variable [DecidableEq E] {t : List Bool}

def mark : List (Pair E) → List Bool → (E → P) → (E → P)
  | g::l,b::t,d => mark l t (bump (if b then g.right else g.left) g.power d)
  | _,_,d => d

def emits (f : List (Star E)) (l : List (Pair E)) (d : E → P) :=
  ∃ t : List Bool,t.length=l.length ∧ score f (mark l t d)≠0

omit [DecidableEq E] in
theorem signal_split (v : ok f (g::l)) (p : Proper f x) :
    signal f (g::l) x=fun y =>
       exp (g.power*y g.right) * signal f l x y +
       g.phase x * (exp (g.power*y g.left) * signal f l x y) := by
  funext y
  by_cases w : Proper f y
  · have u := v _ List.mem_cons_self
    simp only [signal,keep,test_ok _ _ w,mul1,
      Pair.resolve u.1 (u.2.2.2 _ p) (u.2.2.2 _ w),spread,massoc]
  simp only [signal,test_bad _ _ w,mul0,add0]

theorem read_both (v : ok f (g::l)) (p : Proper f x) (d : E → P) :
    read (names f) (signal f (g::l) x) d =
    read (names f) (signal f l x) (bump g.right g.power d) +
    g.phase x * read (names f) (signal f l x) (bump g.left g.power d) := by
  obtain ⟨_,r,t,_⟩ := v g List.mem_cons_self
  rw [signal_split v p, read_add, read_scale, read_shift _ (names_nodup f) _ (in_names.mpr t),
    read_shift _ (names_nodup f) _ (in_names.mpr r)]

theorem open_leaf (v : ok f l) (p : Proper f x)
    (w : read (names f) (signal f l x) d ≠ 0) : emits f l d := by
  induction l generalizing d with
  | nil =>
    refine ⟨[],rfl,?_⟩
    have eq : signal f [] x=test f := by funext y; rw [signal,keep,one_mul]
    rw [eq] at w
    exact w
  | cons g l ih =>
    rw [read_both v p] at w
    have u : ok f l := fun _ m => v _ (List.mem_cons_of_mem _ m)
    by_cases t : read (names f) (signal f l x) (bump g.right g.power d)=0
    · have h : read (names f) (signal f l x) (bump g.left g.power d)≠0 := by
        intro a
        exact w (by rw [t,a,mul0,zero_add])
      obtain ⟨s,b,q⟩ := ih u h
      exact ⟨false::s,by simp [b],q⟩
    obtain ⟨s,b,q⟩ := ih u t
    exact ⟨true::s,by simp [b],q⟩

theorem exists_mark (m : e∈edges f) (v : ok f l) (p : Proper f x)
    (u : Isolates f l x) (z : glue l=.z) : emits f l bare :=
  open_leaf v p (by rw [isolated_value m v p u z];exact exp_nz _)

theorem bound (v : ok f l) (t : List Bool) (d : E → P) :
    mass (names f) (mark l t d) ≤ mass (names f) d + price l := by
  induction l generalizing t d with
  | nil => simp [mark,price]
  | cons g l ih =>
    cases t with
    | nil => simp [mark]
    | cons b t =>
      let a := if b then g.right else g.left
      obtain ⟨_,w,j,_⟩ := v g List.mem_cons_self
      have p : a∈names f := in_names.mpr (by cases b <;> first | exact w | exact j)
      have h := ih (fun _ m => v _ (List.mem_cons_of_mem _ m)) t (bump a g.power d)
      have k := mass_bump _ (names_nodup f) p g.power d
      change mass (names f) (mark l t (bump a g.power d)) ≤ _
      rw [price];omega

end Xinghan.Marked.Ports
