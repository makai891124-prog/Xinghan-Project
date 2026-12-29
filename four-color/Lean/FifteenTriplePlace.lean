import FifteenTripleJoin

/-!
向真实边名写回两份独立选择与三条接线。分别核对两边内存未被破坏、接线确实只写一次、总费用可分。
-/
namespace Xinghan.Marked.Triple

open Q Diamond

variable {E : Type} [DecidableEq E] {s t : List E} {f g : List (Star E)} {v : Star E}
variable {d c b : E → P}
variable {j k : P} {a b' : Nat}

open Mode

def sample (s : List E) (f : List (Star E)) (v : Star E) (d : E → P) :=
  part s (test f) d (seed v)

theorem active (h : sample s f v d = exp j) : summary s f v d = live (charge s d) j := by
  change pack (charge s d) (sample s f v d) = _
  rw [h,pack]

theorem inactive (h : sample s f v d = 0) : summary s f v d = off := by
  change pack (charge s d) (sample s f v d) = _
  rw [h]
  rfl

theorem same_reading (a : ∀ x ∈ s, c x=d x) :
    sample s f v c = sample s f v d :=
  read_congr s _ a

omit [DecidableEq E] in
theorem same_cost (a : ∀ x ∈ s, c x=d x) : mass s c=mass s d := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    rw [mass,mass,a _ List.mem_cons_self,ih (fun x m => a x (List.mem_cons_of_mem _ m))]

def write (v : Star E) (h : Star P) (e : E) : P :=
  if e=v.1 then h.1 else if e=v.2.1 then h.2.1 else h.2.2

def joinDots (v : Star E) (s t : List E) (d b : E → P) (h : Star P) :=
  mix s d (mix t b (write v h))

def cost (h : Star P) := dots h.1 + (dots h.2.1 + dots h.2.2)

def face (v : Star E) (d : E → P) : Star P := (d v.1,d v.2.1,d v.2.2)

theorem Join.left_agrees (_p : Join s t f g v) (h : Star P) (d b : E → P) :
    ∀ x ∈ s, joinDots v s t d b h x = d x := by
  intro x m
  simp [joinDots,mix,m]

theorem Join.right_agrees (p : Join s t f g v) (h : Star P) (d b : E → P) :
    ∀ x ∈ t, joinDots v s t d b h x = b x := by
  intro x m
  have q : x ∉ s := fun l => p.apart x l m
  simp [joinDots,mix,m,q]

theorem Join.actual_face (p : Join s t f g v) (h : Star P) (d b : E → P) :
    face v (joinDots v s t d b h) = h := by
  have out (e : E) (a : e ∈ legs v) : joinDots v s t d b h e=write v h e := by
    simp [joinDots,mix,p.left.outside a,p.right.outside a]
  have q := p.left.separate
  simp [legs] at q
  obtain ⟨⟨u,w⟩,y⟩ := q
  rw [face,out v.1 (by simp [legs]),out v.2.1 (by simp [legs]),out v.2.2 (by simp [legs])]
  simp [write,Ne.symm u,Ne.symm w,Ne.symm y]

theorem split_cost (p : Join s t f g v) (d : E → P) :
    mass (names (f++g)) d = mass s d + mass t d + cost (face v d) := by
  rw [mass_perm p.order,Branch.cost_right,Branch.cost_right]
  rfl

theorem Join.price (p : Join s t f g v) (d b : E → P) (h : Star P) :
    mass (names (f++g)) (joinDots v s t d b h) = mass s d + mass t b + cost h := by
  rw [split_cost p,p.actual_face,same_cost (p.left_agrees h d b),same_cost (p.right_agrees h d b)]

end Xinghan.Marked.Triple
