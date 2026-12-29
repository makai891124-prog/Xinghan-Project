import FifteenRibbonRoots

/-!
只翻一组。顶点的两个非中心端口总是一起翻。求和时，翻动相当于换变量。
-/
namespace Xinghan.Marked.Ribbon

open Q Needle Compass

variable {E : Type} {fs : List (Star E)} {M L T s : List E}
variable {x y z u v : E} {b c d : E → P}
variable [DecidableEq E]

noncomputable def change (fs : List (Star E)) (M : List E) (x y : E) (i : P) : P := by
  classical
  exact if Group fs M x y then -i else i

noncomputable def flip (fs : List (Star E)) (M : List E) (x : E) (c : E → P) (y : E) :=
  change fs M x y (c y)

theorem flip_yes (t : Group fs M x y) : flip fs M x b y= -b y := by
  classical
  simp only [flip,change,ite_eq_left t]

theorem flip_no (t : ¬Group fs M x y) : flip fs M x b y=b y := by
  classical
  simp only [flip,change,ite_eq_right t]

theorem twice (fs : List (Star E)) (M : List E) (x : E) (c : E → P) :
    flip fs M x (flip fs M x c)=c := by
  funext y
  by_cases h : Group fs M x y
  · rw [flip_yes h,flip_yes h,nn]
  rw [flip_no h,flip_no h]

theorem fixed_center (u : Active fs M x) (t : y∈M) : flip fs M x c y=c y :=
  flip_no fun h => empty_slot h u.2 t

theorem valid_switch (m : Matching fs M) (u : Active fs M x) (g : Realizes fs M c) :
    Realizes fs M (flip fs M x c) := by
  have a : blank M (flip fs M x c) := by
    intro y e
    rw [fixed_center u e,g.2 y e]
  refine ⟨proper_of m a ?_,a⟩
  intro y z t
  by_cases h : Group fs M x y
  · rw [flip_yes h,flip_yes (meet h (link t))]
    have q : Realizes fs M (fun e => -c e) :=
      ⟨invert g.1,by intro e i;change -c e=P.z;rw [g.2 _ i];rfl⟩
    exact untraced (b:=fun e => -c e) (x:=y) (y:=z) q t
  rw [flip_no h,flip_no (show ¬Group fs M x z from fun i => h (meet i (back (link t))))]
  exact untraced g t

theorem put_switch (fs : List (Star E)) (M : List E) (x y : E) (i : P) (c : E → P) :
    flip fs M x (put y i c)=put y (change fs M x y i) (flip fs M x c) := by
  funext z
  by_cases a : z=y
  · subst z; rw [put_at]; unfold flip; rw [put_at]
  rw [put_off a]
  unfold flip
  rw [put_off a]

theorem read_flip (s : List E) (fs : List (Star E)) (M : List E)
    (x : E) (f : Row E) :
    read s (fun c => f (flip fs M x c)) bare = read s f bare := by
  classical
  induction s generalizing f with
  | nil =>
    rw [read,read,show flip fs M x bare=bare by
        funext y;unfold flip change;split <;> rfl]
  | cons y s ih =>
    rw [read,read,show bare y=P.z from rfl,step_zero,step_zero]
    simp only [put_switch]
    by_cases t : Group fs M x y
    · simp only [change,ite_eq_left t,show -P.z=P.z from rfl,show -P.a=P.b from rfl,
        show -P.b=P.a from rfl]
      rw [ih (fun c => f (put y .z c)),ih (fun c => f (put y .b c)),
        ih (fun c => f (put y .a c)),assocQ,assocQ,plusQ (read s (fun c => f (put y .b c)) bare)]
    simp only [change,ite_eq_right t]
    rw [ih (fun c => f (put y .z c)),ih (fun c => f (put y .a c)),ih (fun c => f (put y .b c))]

end Xinghan.Marked.Ribbon
