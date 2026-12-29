import FifteenPortsTree

/-!
保留一组变化列。一个线性读数若看不见这些列，也就看不见任何符合先前条件的变化。最开始每条边各有一列。
-/
namespace Xinghan.Marked.Ports

open Q
variable {E : Type} {f : List (Star E)} {s : List E} {x y d c : E → P}
variable {a b e : E} {l r : List (Pair E)} {g : Pair E} {i j : P}
variable {v w : Star E} {A B : List (Star E)}
variable {L R : List (Form E)} {h : Form E}

variable {W : List (E → P)}

def silent (L : List (Form E)) (x : E → P) := ∀ r∈L, r x=.z

def Pool (s : List E) (L : List (Form E)) (W : List (E → P)) :=
  (∀ w∈W,silent L w) ∧ ∀ r : Form E,Linear r → Supported s r →
    (∀ w∈W,r w=.z) → ∀ x,silent L x → r x=.z

theorem zero_form (a : Linear h) : h bare=.z := by
  have m : mix (bare : E → P) bare .a=bare := rfl
  have k := a bare bare .a
  rw [m] at k
  generalize h bare=i at k ⊢
  cases i <;> first | rfl | contradiction

variable [DecidableEq E]

def column (e : E) : E → P := put e .a bare

def build : List E → (E → P) → (E → P)
  | [],_ => bare
  | a::t,x => mix (build t x) (column a) (x a)

theorem build_off (t : e∉s) (x : E → P) : build s x e=.z := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.mem_cons,not_or] at t
    rw [build,mix,column,put_off t.1,ih t.2]
    simp [bare]; rfl

theorem build_on (t : s.Nodup) (x : E → P) (u : e∈s) : build s x e=x e := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    obtain ⟨v,w⟩ := List.nodup_cons.mp t
    rw [build,mix,column]
    by_cases k : e=a
    · rw [k,put_at,build_off v]; simp
    · rw [put_off k,ih w ((List.mem_cons.mp u).resolve_left k)]
      simp [bare]

theorem initial (t : s.Nodup) : Pool s [] (s.map column) := by
  constructor
  · simp [silent]
  intro r a b q x _
  have h (T : List E) (p : T ⊆ s) : r (build T x)=.z := by
    induction T with
    | nil => exact zero_form a
    | cons e T ih =>
      rw [build,a,ih (fun _ m => p (List.mem_cons_of_mem _ m)),
        q _ (List.mem_map_of_mem (p List.mem_cons_self))]
      simp; rfl
  rw [← b (build s x) x (fun _ u => build_on t x u)]
  exact h _ (List.Subset.refl _)

end Xinghan.Marked.Ports
