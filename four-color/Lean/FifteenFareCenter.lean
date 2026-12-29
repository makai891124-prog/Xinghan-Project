import FifteenFareCluster

/-!
两道全灭题若只在核心不同，固定核心，三个外侧位置同时对换。用第一列和第二列的相对符号区分两对。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}
variable {m : Nat}
variable {d : Axes}


theorem center_pair (e : Case d g a b) (s : Center a b)
    (t : Locks d.i d.j d.k a) (p : a.core=d.i) : Paired g := by
  have l := t.1.mp p
  have q : d.j≠a.second := fun m => d.ij (p.symm.trans (t.2.1.mpr m.symm))
  have k : d.k≠a.third := fun m => d.ik (p.symm.trans (t.2.2.mpr m.symm))
  obtain ⟨v,r⟩ := left_over q
  obtain ⟨w,f⟩ := left_over k
  obtain ⟨u,m⟩ := left_over s.1
  have offer (i j : P) (a1 : Flip d.i i j) (tag : State → Prop)
      (x : tag (row u i a.second a.third)) (y : tag (row u j v w)) :
      Link g (fun x => tag (d.read x)) := by
    have c : lands a b (row u i a.second a.third) := by
      have n := trivial_test m.2.1
      refine ⟨rfl,?_,?_⟩
      · simp only [measure,row,l,n,trivial_test a1.1]; simp [side]
      · simp only [measure,row,← s.2.1,← s.2.2.1,← s.2.2.2,l,trivial_test m.2.2,
          trivial_test a1.1]; simp [side]
    have d1 : Hidden d.i d.j d.k (row u i a.second a.third) (row u j v w) :=
      turn_all (d:=d) a1 r f
    have c1 : lands a b (row u j v w) := by
      have h := (d1 a t).symm.trans c.2.1
      refine ⟨rfl,h,?_⟩
      simp only [measure,row,trivial_test m.2.1] at h
      simp only [measure,row,trivial_test m.2.2,← s.2.1,← s.2.2.1,← s.2.2.2]
      exact h
    exact produce_link e c c1 (fun h => a1.2.2 (congrArg State.first h)) d1 x y
  let key := fun x : State => (x.first=d.j ↔ x.second=a.second)
  have t0 : Flip d.i d.j d.k := ⟨d.ij,d.ik,d.jk⟩
  refine ⟨fun x => key (d.read x),
    offer d.j d.k t0 key ?_ ?_,offer d.k d.j (rotate_flip t0) (fun x => ¬key x) ?_ ?_⟩ <;>
    simp [key,row,d.jk.symm,r.2.2.symm]

end Xinghan.Marked.Listen.Hear.Fee
