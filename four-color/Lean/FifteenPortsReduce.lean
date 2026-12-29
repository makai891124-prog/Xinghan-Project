import FifteenPortsProject

/-!
先消去全部三边之和。找不到可以拨动新读数的列，就已经证明该读数由旧条件决定。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}
variable {L R : List (Form E)} {h : Form E}
variable {W : List (E → P)} {r₁ r₂ : Form E}

def pivot (h : Form E) (W : List (E → P)) := W.find? (fun w => decide (h w≠.z))

def step (h : Form E) (W : List (E → P)) :=
  match pivot h W with
  | none => W
  | some y => W.map (squash h y)

def reduce (W : List (E → P)) : List (Form E) → List (E → P)
  | [] => W
  | h::L => step h (reduce W L)

theorem no_pivot (p : Pool s L W) (a : Linear h) (b : Supported s h)
    (u : pivot h W=none) (x : E → P) (l : silent L x) : h x=.z := by
  refine p.2 _ a b ?_ x l
  intro w t
  simpa using List.find?_eq_none.mp u w t

theorem found (t : pivot h W=some y) : y∈W ∧ h y≠.z :=
  ⟨List.mem_of_find?_eq_some t,by simpa using List.find?_some (p:=fun x => decide (h x ≠ .z)) t⟩

theorem step_pool (p : Pool s L W) (a : Linear h) (b : Supported s h)
    (m : ∀ r∈L,Linear r) : Pool s (h::L) (step h W) := by
  unfold step
  cases t : pivot h W with
  | none =>
    constructor
    · intro w z r v
      rcases List.mem_cons.mp v with rfl|v
      · exact no_pivot p a b t w (p.1 w z)
      · exact p.1 _ z _ v
    · intro r c d g x l
      exact p.2 r c d g x (fun i z => l i (List.mem_cons_of_mem _ z))
  | some y =>
    exact squash_pool p a b (found t).1 (found t).2 m

def localRows (s : List E) (L : List (Form E)) := ∀ h∈L, Linear h ∧ Supported s h

theorem reduce_pool [DecidableEq E] (d : s.Nodup) (h : localRows s L) :
    Pool s L (reduce (s.map column) L) := by
  induction L with
  | nil => exact initial d
  | cons r L ih =>
    have k : localRows s L := fun _ m => h _ (List.mem_cons_of_mem _ m)
    obtain ⟨a,b⟩ := h r List.mem_cons_self
    exact step_pool (ih k) a b (fun _ m => (k _ m).1)

theorem local_totals (f : List (Star E)) [DecidableEq E] :
    localRows (names f) (f.map total) := by
  intro h m
  obtain ⟨v,k,rfl⟩ := List.mem_map.mp m
  exact ⟨linear_total v,(support_three k).1⟩

theorem quiet (u : silent L x) (t : R⊆L) : silent R x := fun _ m => u _ (t m)

end Xinghan.Marked.Ports
