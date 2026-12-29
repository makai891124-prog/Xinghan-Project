import FifteenPortsGate

/-!
记录每个端口对的相对转向。保持全体转向的实现若只相差同一次整体平移，便只剩三个相容实现。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}

def amplitude : List (Pair E) → (E → P) → P
  | [],_ => .z
  | g::l,x => g.power*x g.left + amplitude l x

def keep : List (Pair E) → (E → P) → (E → P) → Q
  | [],_,_ => 1
  | g::l,x,y => g.reading x y * keep l x y

theorem opens (h : agrees l x y) : keep l x y=exp (amplitude l y) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [keep,Pair.reading,ite_eq_left (h g List.mem_cons_self),amplitude,exp_add,
      ih (fun t m => h _ (List.mem_cons_of_mem _ m))]

theorem closes (h : ¬agrees l x y) : keep l x y=0 := by
  induction l with
  | nil => exact False.elim (h (by simp [agrees]))
  | cons g l ih =>
    rw [keep,Pair.reading]
    split
    next p =>
      have r : ¬agrees l x y := by
        intro k
        refine h ?_
        intro t m
        rcases List.mem_cons.mp m with rfl|n
        · exact p
        exact k _ n
      rw [ih r,mul0]
    exact zero_mul _

def offset (x : E → P) (j : P) : E → P := fun e => j + x e

def Along (f : List (Star E)) (x y : E → P) (j : P) :=
  ∀ e∈edges f,y e=offset x j e

def Isolates (f : List (Star E)) (l : List (Pair E)) (x : E → P) :=
  ∀ y,Proper f y → agrees l x y → ∃ j, Along f x y j

def Separates (f : List (Star E)) (l : List (Pair E)) :=
  ∀ x, Proper f x → Isolates f l x

theorem offset_rule (h : Proper f x) (j : P) : Proper f (offset x j) := by
  cases j with
  | z => exact h
  | a => exact (proper_rot _ _).mpr h
  | b =>
    have u : offset x .b=offset (offset x .a) .a := by
      funext e
      simp only [offset,← assocp]
      rfl
    rw [u]
    exact (proper_rot ..).mpr ((proper_rot ..).mpr h)

theorem all_edges (f : List (Star E)) : Covers (edges f) f := by
  induction f with
  | nil => simp [Covers]
  | cons v f ih =>
    rcases v with ⟨a,b,c⟩
    intro w m
    rcases List.mem_cons.mp m with rfl|n
    · simp [edges]
    obtain ⟨i,j,k⟩ := ih _ n
    simp [edges,i,j,k]

theorem along_law (p : Proper f x) (w : Along f x y j) : Proper f y :=
  proper_agrees (all_edges f) (fun _ m => (w _ m).symm) (offset_rule p j)

theorem along_ok (v : ok f l) (w : Along f x y j) : agrees l x y := by
  intro g m
  obtain ⟨_,p,q,_⟩ := v _ m
  rw [Pair.delta,Pair.delta,w _ p,w _ q]
  simp only [offset,invp,twist j _ (-j),pn,pz]

theorem along_weight (v : ok f l) (w : Along f x y j) :
    amplitude l y=glue l * j + amplitude l x := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [amplitude,amplitude,glue,w _ (v g List.mem_cons_self).2.1,
      ih (fun _ m => v _ (List.mem_cons_of_mem _ m)),offset,distpr,distp,twist]

theorem eq_angle (v : ok f l) (w : Along f x y j) (z : glue l=.z) :
    keep l x y=exp (amplitude l x) := by
  rw [opens (along_ok v w),along_weight v w,z,ztimes,pz]

end Xinghan.Marked.Ports
