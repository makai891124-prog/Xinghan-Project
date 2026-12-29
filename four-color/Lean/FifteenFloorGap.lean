import FifteenFloorCover

/-!
两个未触及的面，若相邻，就有三人和另一对。若相对，下一条边不可能同时碰到两个面，故至少一对留在全灭分支。
-/
namespace Xinghan.Marked.Listen.Hear.Floor

open Q DASFoundations Tree Fee Faces

variable {g h d b c : Event} {x y z : State} {s : Physical} {p q : Probe}
variable {n m : Nat} {v w : Face} {F G : Paint} {e : Border} {l : List Border}
variable {a b' c' t : Border} {i j : P}

theorem off_dot (k : ¬touch e v) : e.read (dot v)=false := by
  have i : e.left≠v := fun t => k (.inl t.symm)
  have j : e.right≠v := fun t => k (.inr t.symm)
  simp [Border.read,dot,i,j]

theorem still_dot (a : free l v) : Silent (dot v) l := fun _ t => off_dot (a _ t)

theorem adjacent_free (i : free l v) (j : free l w) (a : v.1≠w.1) :
    Tied (remain l) := by
  have k : Silent (duo v w) l := by
    intro e f
    rw [duo,sum_edge,still_dot i e f,still_dot j e f]
    rfl
  exact form k (still_dot i) (by rw [duo_cards a]; exact Int.le_refl _) (by rw [dot_cards]; exact Int.le_refl _) (spread a v)

theorem away (d : v≠w) (a : v.1=w.1) (e : Border) :
    ¬touch e v ∨ ¬touch e w := by
  have u := arms e
  unfold touch
  grind

theorem opposite_free (i : free l v) (j : free l w) (d : v≠w) (a : v.1=w.1) :
    Wall (remain l) := by
  refine ⟨⟨_,behind (still_dot i),price_field _,(by rw [dot_cards]; exact Int.le_refl _)⟩,?_⟩
  intro p f
  obtain ⟨e,b⟩ := Faces.one f
  left
  have pass (u : Face) (k : free l u) (t : ¬touch e u) :
      Pack (branch (remain l) (shape p) false) 2 := by
    rw [← add_single b]
    have g : free (e::l) u := by
      intro y r
      rcases List.mem_cons.mp r with rfl|m
      · exact t
      exact k y m
    exact ⟨_,behind (still_dot g),price_field _,(by rw [dot_cards]; exact Int.le_refl _)⟩
  exact (away d a e).elim (pass v i) (pass w j)

theorem holes (i : free l v) (j : free l w) (d : v≠w) : Wall (remain l) := by
  by_cases a : v.1=w.1
  · exact opposite_free i j d a
  exact obstruction (adjacent_free i j a)

theorem third_axis {u : Face} (d : v≠w) (a : v.1=w.1) (i : u≠v) (j : u≠w) :
    v.1≠u.1 := by
  rintro b
  have aux (x y z : Bool) (p : x≠y) (q : z≠x) (r : z≠y) : False := by
    revert p q r; cases x <;> cases y <;> cases z <;> decide
  exact aux v.2 w.2 u.2 (fun h => d (Prod.ext a h))
    (fun h => i (Prod.ext b.symm h)) (fun h => j (Prod.ext (b.symm.trans a) h))

end Xinghan.Marked.Listen.Hear.Floor
