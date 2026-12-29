import FifteenPriorSides

/-!
两侧各自能相邻连通恰好保证可以拿四条同号边，再加一条异号边连通全图。反向证明只用一条异号边碰不到一对相对面。
-/
namespace Xinghan.Marked.Listen.Hear.Prior

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task Mean

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}
variable {L R T : List Border}

theorem join_bit (h : GoodSide F) (t : e.read F=true) :
    Connected (quiet F++[e]) := by
  apply join_all
  intro G k
  have u : Silent G (quiet F) := fun r m => k r (List.mem_append_left _ m)
  have g : G e.left=G e.right := by_xor (k e (by simp))
  refine ⟨G e.left,fun v => ?_⟩
  have dich : F v=F e.left ∨ F v=F e.right := by
    rw [Border.read] at t
    have bit (a b c : Bool) (u : (b ^^ c)=true) : a=b ∨ a=c := by
      revert u;cases a <;> cases b <;> cases c <;> decide
    exact bit _ _ _ t
  exact dich.elim (follow_side h u) (fun f => (follow_side h u f).trans g.symm)

theorem make_cut (h : GoodSide F) (t : ¬Constant F) : CanSave F := by
  obtain ⟨e,k⟩ := bright t
  obtain ⟨l,i,j,v⟩ := short_bridge (join_bit h k) (no_switch F) k
  exact ⟨l,e,i,j,v⟩

theorem no_lonely (k : Connected l) (v : Face) : ¬Floor.free l v := by
  intro a
  obtain ⟨z,c⟩ := constant_on k (still_dot a)
  let w : Face := (Faces.turn v.1,false)
  have g : w≠v := fun t => (Faces.orbit v.1).1 (congrArg Prod.fst t.symm)
  have b := (c w).trans (c v).symm
  simp [dot,g] at b

theorem must_touch (h : Connected (l++[e])) (a : Silent F l) (t : ¬touch e v) :
    ∃ w : Face,w.1≠v.1 ∧ F w=F v := by
  apply Classical.byContradiction
  intro no
  apply no_lonely h v
  intro r m y
  rcases List.mem_append.mp m with i|i
  · have p : F r.left=F r.right := by_xor (a _ i)
    rcases y with rfl|rfl
    · exact no ⟨_,(arms r).symm,p.symm⟩
    exact no ⟨_,arms r,p⟩
  exact t ((List.mem_singleton.mp i) ▸ y)

theorem needed (h : CanSave F) : GoodSide F := by
  obtain ⟨l,e,_,a,k⟩ := h
  intro v w g i u
  rcases away g i e with j|j
  · exact must_touch k a j
  obtain ⟨t,b,c⟩ := must_touch k a j
  exact ⟨t,by rwa [i],c.trans u.symm⟩

theorem exactly (u : ¬Constant F) : CanSave F ↔ GoodSide F :=
  ⟨needed,fun k => make_cut k u⟩

end Xinghan.Marked.Listen.Hear.Prior
