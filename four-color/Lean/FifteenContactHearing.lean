import FifteenContactTree

namespace Xinghan.Marked.Contact.Fault.Tree

def depth : Tree → Nat
  | leaf _ => 0
  | node _ l r => max l.depth r.depth + 1

def probe : Tree :=
  node u (node .three (leaf .silent) (node v (leaf .zero) (leaf a)))
    (node a (node v (leaf b) (node w (leaf c) (node b (leaf mid) (leaf u))))
      (node b (leaf v) (node c (leaf w) (node .zero (leaf top) (leaf .three)))))

/-- One seed specifies potential readings at every node, for both true bits. -/
abbrev Tape := Tree → Bool → Bool
def honest : Tape := fun _ b₀ => b₀

def run (s : Tape) (x : Kind) : Tree → Kind
  | leaf y => y
  | node q l r =>
    if s (node q l r) (ask x q) then run s x r else run s x l

def feeAt (i j : Nat) (t : Bool) := if t then j else i

def cost (i j : Nat) (x : Kind) : Tree → Nat
  | leaf _ => 0
  | node q l r => feeAt i j (ask x q) +
    (if ask x q then cost i j x r else cost i j x l)

def misses {α : Type} [DecidableEq α] (f : Tape → α) (a₀ : α) : List Tape → Nat
  | [] => 0
  | s::ss => (if f s=a₀ then 0 else 1) + misses f a₀ ss

theorem misses_le {α : Type} [DecidableEq α] (f : Tape → α) (a₀ : α) (ss : List Tape) :
    misses f a₀ ss ≤ ss.length := by
  induction ss with
  | nil => simp [misses]
  | cons s ss ih =>
    simp only [misses,List.length_cons]
    split <;> omega

/-- If the first bit is right, follow the same branch. If it is wrong, pay one.
    The same seed is used above and below. -/
theorem union (q : Kind) (l r : Tree) (x : Kind) (ss : List Tape) :
    misses (fun s => run s x (node q l r)) x ss ≤
    misses (fun s => s (node q l r) (ask x q)) (ask x q) ss +
    misses (fun s => run s x (if ask x q then r else l)) x ss := by
  induction ss with
  | nil => simp [misses]
  | cons s ss ih =>
    simp only [misses]
    by_cases eq : s (node q l r) (ask x q)=ask x q
    · have same : run s x (node q l r) = run s x (if ask x q then r else l) := by
        rw [run,eq]
        cases ask x q <;> rfl
      simp only [same,eq,↓reduceIte]
      omega
    simp only [eq,↓reduceIte]
    split <;> omega

/-- A constraint on potential bits before conditioning on arrival. -/
def Marginal (ss : List Tape) (i j : Nat) (T : Tree) : Prop :=
  match T with
  | leaf _ => True
  | node q l r =>
    (∀ d, misses (fun s => s (node q l r) d) d ss ≤ feeAt i j d) ∧
    Marginal ss i j l ∧ Marginal ss i j r

theorem control (ss : List Tape) (i j : Nat) (x : Kind) (T : Tree)
    (m : Marginal ss i j T) (correct : run honest x T=x) :
    misses (fun s => run s x T) x ss ≤ cost i j x T := by
  induction T with
  | leaf y =>
    change y=x at correct
    subst y
    simp only [run,cost]
    induction ss with
    | nil => simp [misses]
    | cons s ss ih => simp_all [misses,Marginal]
  | node q l r hl hr =>
    rw [Marginal] at m
    rw [run] at correct
    apply Nat.le_trans (union q l r x ss)
    rw [cost]
    apply Nat.add_le_add (m.1 _)
    unfold honest at correct
    cases h : ask x q with
    | false =>
      simp only [h,Bool.false_eq_true,↓reduceIte] at correct ⊢
      exact hl m.2.1 correct
    | true =>
      simp only [h,↓reduceIte] at correct ⊢
      exact hr m.2.2 correct

end Xinghan.Marked.Contact.Fault.Tree
