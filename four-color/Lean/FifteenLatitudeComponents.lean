import FifteenLatitudeDots

/-!
在最优路径上，假如还有第三个居中分量，可以只改它的第二位。首圈两个读数不动却有另一份全图记录，与重放的唯一性矛盾。
-/
namespace Xinghan.Marked.Latitude

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)

variable {n k : Nat} {i j x y : Fin n} {r t : Fin k} {w : Color} {c : Nat → Fin n}

variable {h : 2≤n} {p q : Site n k → Bool}

open Xinghan.Marked.Latitude.Site

variable {u v a b : Site n (k+1)}

abbrev mid (h : 2≤n) (c : Nat → Fin n) (k : Nat) :=
  Meeting.Middle (net h (k+1)) (Meeting.sides (changed c))

abbrev component (h : 2≤n) (c : Nat → Fin n) (k : Nat) :=
  Meeting.block (net h (k+1)) (Meeting.sides (changed c))

def rootA (k : Nat) (c : Nat → Fin n) : Site n (k+1) := ring (first k) (c 0)
def rootB (k : Nat) (c : Nat → Fin n) : Site n (k+1) := ring (first k) (successor (c 0))

theorem roots (h : 2≤n) (k : Nat) (c : Nat → Fin n) :
    changed c (rootA k c)=true ∧ changed c (rootB k c)=false := by
  simp [rootA,rootB,changed,first,base,moves h,odd]

theorem fixed_two (o : n%2=1) {q t : Site n (k+1) → Bool}
    (g : Safe h (changed c) q) (m : Safe h (changed c) t)
    (x : q (rootA k c) = t (rootA k c)) (y : q (rootB k c) = t (rootB k c)) : q=t := by
  have z : data c q (first k) = data c t (first k) :=
    Prod.ext x (congrArg (!·) y)
  have w : compiled c (data c q (first k)) = q := decoded o g (by omega)
  rw [z] at w
  exact w.symm.trans (decoded o m (by omega))

theorem rooted (h : 2≤n) (o : n%2=1) (m : Path c (k+1)) (u : Site n (k+1)) :
    component h c k u=component h c k (rootA k c) ∨
    component h c k u=component h c k (rootB k c) := by
  classical
  apply Classical.byContradiction
  intro e
  let f (i : Site n (k+1)) := decide (component h c k u=component h c k i)
  have u₀ := Meeting.symmetric_of_split (full h o m (false,false)).1
  have t : Meeting.Constant (net h (k+1)) (Meeting.sides (changed c)) f := by
    intro i j e
    simp only [f,component,Meeting.blocks u₀ e]
  have x : f (rootA k c)=false := decide_eq_false (fun q => e (.inl q))
  have y : f (rootB k c)=false := decide_eq_false (fun q => e (.inr q))
  have z : f u=true := decide_eq_true rfl
  have s := solves h o m (false,false)
  have s' := safe_iff.mpr (Meeting.shift (safe_iff.mp s) t)
  have d := fixed_two o s s' (by simp [Meeting.sum,x]) (by simp [Meeting.sum,y])
  have v := congrFun d u
  simp [Meeting.sum,z] at v


theorem same_bit (h : 2≤n) (o : n%2=1) (m : Path c (k+1)) (a b : Site n (k+1)) :
    component h c k a = component h c k b ↔ changed c a = changed c b := by
  have t (x y : Site n (k+1)) (s : component h c k x = component h c k y) :
      changed c x=changed c y :=
    Meeting.by_block (Meeting.p_fixed (full h o m (false,false)).1) s
  refine ⟨t _ _,?_⟩
  intro l
  obtain ⟨r,w⟩ := roots h k c
  rcases rooted h o m a with i|i <;> rcases rooted h o m b with j|j
  · exact i.trans j.symm
  · have e := (t _ _ i).symm.trans (l.trans (t _ _ j))
    rw [r,w] at e; contradiction
  · have e := (t _ _ i).symm.trans (l.trans (t _ _ j))
    rw [r,w] at e; contradiction
  exact i.trans j.symm

abbrev outer (h : 2≤n) (c : Nat → Fin n) (k : Nat) :=
  Meeting.Side (net h (k+1)) (Meeting.sides (changed c))

theorem binary_two {a b x y : Bool} (t : a≠b) (s : x≠y) :
    (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  cases a <;> cases b <;> cases x <;> cases y <;> first | decide | contradiction

theorem one_band (o : n%2=1) (m : Path c (k+1)) (e : outer h c k a b) (t : outer h c k u v) :
    Meeting.Band (net h (k+1)) (Meeting.sides (changed c)) a b u v := by
  simp only [Meeting.Band,← show component h c k =
    Meeting.block (net h (k+1)) (Meeting.sides (changed c)) from rfl,same_bit h o m]
  exact binary_two ((Meeting.one _ _).mp e.2) ((Meeting.one _ _).mp t.2)

end Xinghan.Marked.Latitude
