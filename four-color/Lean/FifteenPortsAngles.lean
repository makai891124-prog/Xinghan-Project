import FifteenPortsSelect

/-!
给边上写任意三值数，若每个顶点三条边都同号，它就只能全图常值。这一连通性与合法着色是否存在无关。比较两份实现的差，局部同转向迫使差值相同。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}

def flatAt (v : Star E) (x : E → P) :=
  x v.1=x v.2.1 ∧ x v.1=x v.2.2

def Joined (f : List (Star E)) :=
  ∀ u : E → P,(∀ v∈f,flatAt v u) → ∀ a∈edges f,∀ b∈edges f,u a=u b

def diff (x y : E → P) (e : E) := y e + -x e

def door (v : Star E) (k : P) : Pair E := ⟨v.1,v.2.1,k⟩

def ports (A : List (Star E)) : List (Pair E) := A.map (fun v => door v .a)

theorem same_delta (v : Star E) (x y : E → P) (i : P) :
    (door v i).delta y=(door v i).delta x ↔ diff x y v.1=diff x y v.2.1 := by
  simp only [door,Pair.delta,diff]
  cases y v.1 <;> cases y v.2.1 <;> cases x v.1 <;> cases x v.2.1 <;> decide

theorem total_diff (v : Star E) (a : total v x=.z) (b : total v y=.z) :
    total v (diff x y)=.z := by
  simp only [total,diff] at *
  rw [twist (y v.1) (-x v.1),twist (y v.1+y v.2.1),← invp,← invp,a,b]
  rfl

theorem zero_angle (a : total v x=.z) (b : x v.1=x v.2.1) : flatAt v x := by
  unfold total at a
  rw [← b,pp,addp,cancelp] at a
  exact ⟨b,a.symm⟩

theorem door_ok (m : v∈f) (t : i≠.z) : (door v i).ok f := by
  obtain ⟨a,b,_⟩ := all_edges f v m
  exact ⟨t,a,b,fun _ h => ((sum_zero_iff ..).mp (h _ m)).1⟩

theorem ports_ok (a : A⊆f) : ok f (ports A) := by
  intro g h
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp h
  exact door_ok (a m) (by decide)

theorem recovers (m : e∈edges f) (c : Joined f)
    (w : ∀ v∈f, flatAt v (diff x y)) : ∃ j,Along f x y j := by
  refine ⟨diff x y e,?_⟩
  intro a h
  rw [offset,c _ w e m a h,diff,assocp,np,zp]

theorem local_const (p : Proper f x) (q : Proper f y) (m : v∈f)
    (w : (door v i).delta y=(door v i).delta x) :
    flatAt v (diff x y) :=
  zero_angle (total_diff v ((pass_split ..).mp (p _ m)).1 ((pass_split ..).mp (q _ m)).1)
    ((same_delta ..).mp w)

theorem ports_separate (m : e∈edges f) (c : Joined f) :
    Separates f (ports f) := by
  intro x p y q h
  refine recovers m c ?_
  intro v t
  exact local_const (i:=.a) p q t (h _ (List.mem_map.mpr ⟨v,t,rfl⟩))

end Xinghan.Marked.Ports
