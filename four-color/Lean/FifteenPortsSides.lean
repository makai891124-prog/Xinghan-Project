import FifteenPortsBanks

/-!
两堆各自没有重复的边，因而直接给出二分图证书。若消元程序选满半数顶点，便能在不知道合法着色的前提下保证标记成功。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}
variable {L R : List (Form E)} {h : Form E}
variable {W : List (E → P)} {r₁ r₂ : Form E}

theorem as_hit (v : Star E) (e : E) : Hit v e ↔ e∈edges [v] := by simp [Hit,edges]

theorem each_unique (t : (edges f).Nodup) (w : v∈f) : (edges [v]).Nodup := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem w
  rw [edges_append,show edges (v::r)=edges [v]++edges r from rfl] at t
  exact (List.nodup_append.mp (List.nodup_append.mp t).2.1).1

theorem banks_loopless (d : Banks f) : NoLoop f := by
  obtain ⟨A,B,p,a,b,_⟩ := d
  intro v h
  have t : (edges [v]).Nodup := by
    rcases List.mem_append.mp (p.mem_iff.mp h) with r|r
    · exact each_unique a r
    · exact each_unique b r
  simp [edges] at t
  exact ⟨t.1.1,t.2,Ne.symm t.1.2⟩

variable [DecidableEq E]

def owner : List (Star E) → E → Star E
  | [],e => (e,e,e)
  | v::f,e => if e∈edges [v] then v else owner f e

theorem owns (f : List (Star E)) (e : E) : Hit (owner f e) e := by
  induction f with
  | nil => exact Or.inl rfl
  | cons v f ih =>
    rw [owner]
    split
    next k => exact (as_hit ..).mpr k
    next => exact ih

theorem takes (t : (edges f).Nodup) (u : v∈f) : AllAt (owner f) v := by
  intro e h
  have m := (as_hit ..).mp h
  induction f with
  | nil => contradiction
  | cons w f ih =>
    rw [owner]
    rcases List.mem_cons.mp u with rfl|k
    · simp [m]
    rw [show edges (w::f)=edges [w] ++ edges f from rfl] at t
    obtain ⟨_,b,g⟩ := List.nodup_append.mp t
    have t' : e ∈ edges f := by
      obtain ⟨a,d,c⟩ := all_edges f _ k
      rcases h with rfl|rfl|rfl <;> assumption
    have z : e∉edges [w] := fun j => g e j e t' rfl
    simp [z,ih b k]

theorem banks_sides (d : Banks f) : TwoSides f := by
  obtain ⟨A,B,p,a,b,_⟩ := d
  refine ⟨owner A,owner B,fun e _ => ⟨owns A e,owns B e⟩,?_⟩
  intro v t
  rcases List.mem_append.mp (p.mem_iff.mp t) with k|k
  · exact .inl (takes a k)
  · exact .inr (takes b k)

theorem bank_success (a : e∈edges f) (c : Joined f) (d : Banks f) :
    score f (draw f)=1 := by
  rw [← check_eq,(draw_rule a c).1]
  exact bipartite_proper (banks_loopless d) (banks_sides d)

theorem extra (p : Paired f) (a : e∈edges f) (b : Basis (names f) (f.map total)) :
    2*(listens f).length + 2 ≤ f.length := by
  have k := elect_free (List.Subset.refl f) (local_totals f) (good_start f)
    (List.Subset.refl _) b
  have w := hold_one (A:=listens f) (B:=f) a k
  have u := twice p
  omega

theorem split_width (p : Paired f) (a : e∈edges f) (c : Joined f) :
    Banks f ∨ 2*(listens f).length + 2 ≤ f.length := by
  rcases free_or_rival f with z|z
  · exact .inr (extra p a z)
  · exact .inl (banks p c z)

end Xinghan.Marked.Ports
