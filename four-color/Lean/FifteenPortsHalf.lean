import FifteenPortsElect

/-!
全图平移也是一种独立变化，拨动一条指定边的读数并不影响三边之和与转向。把这一维留出来，所选转向至多占半数顶点。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}
variable {L R : List (Form E)} {h : Form E}
variable {W : List (E → P)} {r₁ r₂ : Form E}

variable [DecidableEq E]

def started (f : List (Star E)) :=
  reduce ((names f).map column) (f.map total)

theorem good_start (f : List (Star E)) :
    Pool (names f) (f.map total) (started f) :=
  reduce_pool (names_nodup f) (local_totals f)

theorem seen (f : List (Star E)) : listens f ⊆ f := elected f _

theorem all_seen (f : List (Star E)) : Tracks f (listens f) (f.map total) :=
  track_all (List.Subset.refl f) (local_totals f) (good_start f)

theorem apart (p : Paired f) (c : Joined f) (t : f≠[]) :
    ∃ T : List (Star E), T.length+1=f.length ∧
      Basis (names f) ((listens f).map turn ++ T.map total) := by
  obtain ⟨T,q,u,b⟩ := tree_rows p c t
  refine ⟨T,u,elect_free (List.Subset.refl f) (local_totals f) (good_start f) ?_ b⟩
  intro r k
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp k
  exact List.mem_map_of_mem (q m)

theorem hold_one (a : e∈edges f)
    (p : Basis (names f) (A.map turn ++ B.map total)) :
    A.length+B.length+1 ≤ (names f).length := by
  let u : Form E := fun x => x e
  have b : Supported (names f) u := fun _ _ q => q _ (in_names.mpr a)
  have q : silent (A.map turn ++ B.map total) (fun _ => .a) := by
    intro h m
    simp only [List.mem_append,List.mem_map] at m
    rcases m with ⟨v,_,rfl⟩|⟨v,_,rfl⟩ <;> rfl
  have p' := insert_form p (h:=u) (by intro x y i; rfl) b q (by intro h; contradiction)
  simpa only [List.length_cons,List.length_append,List.length_map] using dimensions p'

theorem width (p : Paired f) (c : Joined f) (a : e∈edges f) :
    2*(listens f).length ≤ f.length := by
  have t : f≠[] := by intro h; simp [h,edges] at a
  obtain ⟨T,u,b⟩ := apart p c t
  have q := hold_one a b
  have r := twice p
  omega

theorem listens_separate (a : e∈edges f) (c : Joined f) :
    Separates f (ports (listens f)) := by
  intro x p y q h
  have m (v : Star E) (j : v∈f) : total v (diff x y)=.z :=
    total_diff v ((pass_split ..).mp (p _ j)).1 ((pass_split ..).mp (q _ j)).1
  have b : silent (f.map total) (diff x y) := by
    intro r t
    obtain ⟨v,j,rfl⟩ := List.mem_map.mp t
    exact m v j
  have o : Observer (listens f) (diff x y) := by
    intro v j
    rw [turn,cancelp]
    exact (same_delta v x y .a).mp (h _ (List.mem_map.mpr ⟨v,j,rfl⟩))
  refine recovers a c ?_
  intro v j
  have t := all_seen f _ b o _ j
  rw [turn,cancelp] at t
  exact zero_angle (m v j) t

end Xinghan.Marked.Ports
