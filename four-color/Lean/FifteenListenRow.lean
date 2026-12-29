import FifteenListenFee

/-!
同一顶点的三条单点提问有一个异或关系。在每个内部实现上先写行向量，再用域的分配律对所有输入同时成立。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode Diamond

variable {c d b : Nat → P} {i j k r : P}
variable {x y : State}
open DASFoundations

def stick (d : Table) : Probe := ⟨d,face ports d⟩
def wire (i : Nat) := stick (tick i)
def bulb (u : Probe) := lift (merge (mirror u)
  ⟨.z,phase u,phase u,phase u,phase u⟩)

theorem same_save (h : ∀ e ∈ inner, d e=b e) : save d=save b := by
  have w (v) (s : List Nat) (g : ∀ e∈s,d e=b e) : weight s d v=weight s b v := by
    induction s with
    | nil => rfl
    | cons i l ih =>
      rw [weight,weight,g i List.mem_cons_self,ih (fun e m => g e (List.mem_cons_of_mem _ m))]
  simp only [save,key,w _ inner h,Diamond.same_charge h]

theorem from_sheet {u : Probe} (g : ∀ e ∈ allWires, assign u e=d e) (v : Vec) :
    ray v u = ray v (stick d) := by
  have f := (cap concrete).actual_face u.cap3 u.inside bare
  have a := (cap concrete).left_agrees u.cap3 u.inside bare
  have s : mirror u=mirror (stick d) := by
    apply same_save
    intro i m
    exact (a i m).symm.trans (g i (List.mem_append_right _ m))
  have t : phase u=phase (stick d) := by
    have z1 : assign u 1=u.cap3.2.1 := congrArg (fun h => h.2.1) f
    have z2 : assign u 2=u.cap3.2.2 := congrArg (fun h => h.2.2) f
    change u.cap3.2.1+ -u.cap3.2.2=d 1+ -d 2
    rw [← z1,← z2,g 1 (by decide),g 2 (by decide)]
  rw [ray,s,t]
  rfl

def pair (v w : Vec) :=
  v.x0*w.x0 + (v.x1*w.x1 + (v.x2*w.x2+v.x3*w.x3))

theorem product_row (v : Vec) (u : Probe) : ray v u=(bits (pair v (bulb u))).2 := by
  have step (q : Q) (j : P) :
      exp (phase u)*(q*exp j)=q*exp (j+phase u) := by
    rw [prodQ, massoc,exp_add]
  simp only [ray,apply4,splash,step,pair,bulb,lift,merge]

theorem alternate {i j k : Nat} (v : Vec) (p : bulb (wire k)=link (bulb (wire i)) (bulb (wire j))) :
    ray v (wire k)=xor (ray v (wire i)) (ray v (wire j)) := by
  have h (l r : Vec) : pair v (link l r) = pair v l + pair v r := by
    simp only [pair,link,splash]
    rw [swapAdd (v.x2 * _),swapAdd (v.x1 * _),swapAdd (v.x0 * _)]
  simp only [product_row,p,h,qbits]

end Xinghan.Marked.Listen
