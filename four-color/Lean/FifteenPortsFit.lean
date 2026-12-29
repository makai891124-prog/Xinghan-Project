import FifteenPortsExact

/-!
把入选转向任意写成三值数，程序都能逐个拨到指定值。保证的是三边之和，不保证每个未选转向非零。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}
variable {L R : List (Form E)} {h : Form E}
variable {W : List (E → P)} {r₁ r₂ : Form E}

def tune (h : Form E) (y : E → P) (i : P) (x : E → P) :=
  mix x y ((i + -h x)*h y)

theorem tune_here (p : Linear h) (k : h y≠.z) (i : P) (x : E → P) :
    h (tune h y i x)=i := by
  rw [tune,p]
  revert k
  cases h y <;> cases i <;> cases h x <;> decide

theorem tune_keeps (p : Linear r₁) (k : r₁ y=.z) :
    r₁ (tune h y i x)=r₁ x := by
  rw [tune,p,k,timesz,zp]

def fit (r : Star E → P) : List (Star E) → List (E → P) → (E → P) → (E → P)
  | [],_,x => x
  | v::A,W,x =>
    match pivot (turn v) W with
    | none => fit r A W x
    | some y => fit r A (W.map (squash (turn v) y)) (tune (turn v) y (r v) x)

theorem fit_guide [DecidableEq E] (q : A⊆f) (m : localRows (names f) L)
    (p : Pool (names f) L W) (r : Star E → P) (x : E → P) :
    (∀ h∈L,h (fit r A W x)=h x) ∧
    ∀ v∈elect A W,turn v (fit r A W x)=r v := by
  induction A generalizing W L x with
  | nil => exact ⟨fun _ _ => rfl,by simp [elect]⟩
  | cons v A ih =>
    have k : A⊆f := fun _ m => q (List.mem_cons_of_mem _ m)
    rw [fit,elect]
    cases t : pivot (turn v) W with
    | none => exact ih k m p x
    | some y =>
      have a := linear_turn v
      have b := (support_three (q List.mem_cons_self)).2
      have w1 : localRows (names f) (turn v::L) := by
        intro h j
        rcases List.mem_cons.mp j with rfl|g
        · exact ⟨a,b⟩
        · exact m _ g
      obtain ⟨o,j⟩ := found t
      have w2 := squash_pool p a b o j (fun _ u => (m _ u).1)
      obtain ⟨u,h⟩ := ih k w1 w2 (tune (turn v) y (r v) x)
      constructor
      · intro l g
        exact (u _ (List.mem_cons_of_mem _ g)).trans (tune_keeps (m _ g).1 (p.1 _ o _ g))
      · intro w g
        rcases List.mem_append.mp g with l|l
        · exact h _ l
        rw [List.mem_singleton.mp l]
        exact (u _ List.mem_cons_self).trans (tune_here a j _ _)

variable [DecidableEq E]

def realize (f : List (Star E)) (r : Star E → P) := fit r f (started f) bare

theorem tune_all (f : List (Star E)) (r : Star E → P) :
    (∀ v∈f,total v (realize f r)=.z) ∧
    (∀ v∈listens f,turn v (realize f r)=r v) := by
  obtain ⟨a,b⟩ := fit_guide (List.Subset.refl f) (local_totals f) (good_start f) r bare
  exact ⟨fun v m => (a _ (List.mem_map_of_mem m)).trans (zero_form (linear_total v)),b⟩

end Xinghan.Marked.Ports
