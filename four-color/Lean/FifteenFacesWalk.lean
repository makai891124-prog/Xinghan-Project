import FifteenFacesRecord

/-!
选一批第 2 组单点题，是否必有一题亮？答案恰是这些边能否把六个面连通。若未连通，只需把一个连通分量翻面。
-/
namespace Xinghan.Marked.Listen.Hear.Faces

open Q DASFoundations Tree

variable {a b x y : State} {r i j k t u : P} {z : Bool}
variable {p q : Probe} {g : Event} {s : Physical} {n : Nat}
variable {F G : Paint}
variable {l : List Border} {e : Border} {v w : Face}

inductive Reach (l : List Border) : Face → Face → Prop
  | stay (v : Face) : Reach l v v
  | step (e : Border) (h : e∈l) : Reach l e.left e.right
  | back {v w : Face} : Reach l v w → Reach l w v
  | append {v w u : Face} : Reach l v w → Reach l w u → Reach l v u

def Connected (l : List Border) := ∀ v w,Reach l v w
def Silent (F : Paint) (l : List Border) := ∀ e∈l,e.read F=false
def Detects (l : List Border) :=
  ∀ x : State,x.total=.b → ∃ e∈l,lamp (label e) x=true

theorem through (h : Reach l v w) (k : Silent F l) : F v=F w := by
  induction h with
  | stay => rfl
  | step e m => exact Fee.by_xor (k e m)
  | back _ t => exact t.symm
  | append _ _ p q => exact p.trans q

theorem constant_on (h : Connected l) (t : Silent F l) : Constant F :=
  ⟨F (.z,false),fun i => through (h i _) t⟩

theorem cut (h : ¬Connected l) : ∃ F,Silent F l ∧ ¬Constant F := by
  classical
  have r : ∃ v w, ¬Reach l v w := by
    apply Classical.byContradiction
    intro p
    exact h (fun v w => Classical.byContradiction fun q => p ⟨v,w,q⟩)
  obtain ⟨v,w,f⟩ := r
  let F := fun u => decide (Reach l v u)
  refine ⟨F,?_,?_⟩
  · intro e m
    have y := Reach.step e m
    have eq : Reach l v e.left ↔ Reach l v e.right :=
      ⟨fun t => .append t y,fun t => .append t (.back y)⟩
    have z : F e.left=F e.right := by
      apply Bool.eq_iff_iff.mpr
      simpa [F] using eq
    simp [Border.read,z]
  rintro ⟨b',k⟩
  have t := (k v).trans (k w).symm
  simp [F,Reach.stay,f] at t

theorem exact_hit : Detects l ↔ Connected l := by
  constructor
  · intro a
    apply Classical.byContradiction
    intro h
    obtain ⟨F,d,k⟩ := cut h
    obtain ⟨x,p⟩ := (detected F).mpr k
    obtain ⟨e,m,w⟩ := a x p.1
    rw [edge_read e p,d e m] at w
    cases w
  intro h x hx
  apply Classical.byContradiction
  intro a
  have s : Silent (picture x) l := by
    intro e p
    rw [← edge_read e (displays hx)]
    exact Bool.eq_false_iff.mpr (fun v => a ⟨e,p,v⟩)
  exact ((detected _).mp ⟨x,displays hx⟩) (constant_on h s)

end Xinghan.Marked.Listen.Hear.Faces
