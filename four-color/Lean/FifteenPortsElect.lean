import FifteenPortsReduce

/-!
先消去所有顶点的总和，再从头读转向。每收一处，保留的变化列就多满足一个条件。程序只看图的局部次序。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}
variable {L R : List (Form E)} {h : Form E}
variable {W : List (E → P)} {r₁ r₂ : Form E}

def elect : List (Star E) → List (E → P) → List (Star E)
  | [],_ => []
  | v::A,W =>
    match pivot (turn v) W with
    | none => elect A W
    | some y => elect A (W.map (squash (turn v) y)) ++ [v]

def listens (f : List (Star E)) [DecidableEq E] :=
  elect f (reduce ((names f).map column) (f.map total))

def Observer (A : List (Star E)) (x : E → P) := ∀ v∈A,turn v x=.z

def Tracks (A B : List (Star E)) (L : List (Form E)) :=
  ∀ x,silent L x → Observer B x → Observer A x

theorem elected (A : List (Star E)) (W : List (E → P)) : elect A W ⊆ A := by
  induction A generalizing W with
  | nil => exact List.Subset.refl _
  | cons v A ih =>
    intro w m
    rw [elect] at m
    split at m
    · exact List.mem_cons_of_mem _ (ih _ m)
    · rcases List.mem_append.mp m with g|g
      · exact List.mem_cons_of_mem _ (ih _ g)
      · rw [List.mem_singleton.mp g]
        exact List.mem_cons_self

theorem track_all [DecidableEq E] (q : A⊆f) (m : localRows (names f) L)
    (p : Pool (names f) L W) : Tracks A (elect A W) L := by
  induction A generalizing W L with
  | nil => intro x _ _; simp [Observer]
  | cons v A ih =>
    have k : A⊆f := fun _ m => q (List.mem_cons_of_mem _ m)
    have a := linear_turn v
    have b := (support_three (q List.mem_cons_self)).2
    rw [elect]
    cases t : pivot (turn v) W with
    | none =>
      intro x u z w h
      rcases List.mem_cons.mp h with rfl|o
      · exact no_pivot p a b t x u
      · exact ih k m p _ u z _ o
    | some y =>
      have w1 : localRows (names f) (turn v::L) := by
        intro r j
        rcases List.mem_cons.mp j with rfl|g
        · exact ⟨a,b⟩
        · exact m _ g
      have w2 := squash_pool p a b (found t).1 (found t).2 (fun _ o => (m _ o).1)
      intro x u z w g
      have v0 : turn v x=.z := z _ (List.mem_append.mpr (.inr List.mem_cons_self))
      have d : silent (turn v::L) x := by
        intro r j
        rcases List.mem_cons.mp j with rfl|j
        · exact v0
        · exact u _ j
      rcases List.mem_cons.mp g with rfl|o
      · exact v0
      · exact ih k w1 w2 x d (fun _ h => z _ (List.mem_append.mpr (.inl h))) _ o

theorem elect_free [DecidableEq E] (q : A⊆f) (m : localRows (names f) L)
    (p : Pool (names f) L W) (r : R ⊆ L) (b : Basis (names f) R) :
    Basis (names f) ((elect A W).map turn ++ R) := by
  induction A generalizing W L R with
  | nil => exact b
  | cons v A ih =>
    have k : A⊆f := fun _ m => q (List.mem_cons_of_mem _ m)
    rw [elect]
    cases t : pivot (turn v) W with
    | none => exact ih k m p r b
    | some y =>
      have a := linear_turn v
      have h := (support_three (q List.mem_cons_self)).2
      obtain ⟨i,j⟩ := found t
      have w1 : localRows (names f) (turn v::L) := by
        intro u g
        rcases List.mem_cons.mp g with rfl|g
        · exact ⟨a,h⟩
        · exact m _ g
      have w2 := squash_pool p a h i j (fun _ o => (m _ o).1)
      have w3 : (turn v::R) ⊆ (turn v::L) := by
        intro u g
        rcases List.mem_cons.mp g with rfl|g
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (r g)
      have w4 := insert_form b a h (quiet (p.1 _ i) r) j
      rw [List.map_append,List.append_assoc]
      exact ih k w1 w2 w3 w4

end Xinghan.Marked.Ports
