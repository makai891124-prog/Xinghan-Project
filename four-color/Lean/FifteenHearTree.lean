import FifteenHearBeam

/-!
每一步先听上一盏灯，沿回答走到下一题。树高是最坏问数。证明五位问题和真实点表的树能互译，树高不变。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}

inductive Tree (α : Type) where
  | stop
  | fork (p : α) (next : Bool → Tree α)

open Tree

variable {α β : Type}

def depth : Tree α → Nat
  | stop => 0
  | fork _ k => max (depth (k false)) (depth (k true)) + 1

def translate (f : α → β) : Tree α → Tree β
  | stop => stop
  | fork p k => fork (f p) fun z => translate f (k z)

def logBits (a : α → Bool) : Tree α → List Bool
  | stop => []
  | fork p k => (a p)::logBits a (k (a p))

theorem moved (f : α → β) (a : β → Bool) (s : Tree α) :
    logBits a (translate f s) = logBits (fun p => a (f p)) s := by
  induction s with
  | stop => rfl
  | fork p k ih => rw [translate,logBits,logBits,ih]

theorem same_depth (f : α → β) (s : Tree α) :
    depth (translate f s) = depth s := by
  induction s with
  | stop => rfl
  | fork p k ih => simp only [translate,depth,ih]


abbrev Rule := Tree State
abbrev Physical := Tree Probe

def see (x : State) := logBits (fun q => lamp q x)
def execute (d : Table) := logBits (fun p => high (askAt d p))

def Good (s : Rule) := ∀ x y, see x s=see y s → x=y
def Exact (s : Physical) := ∀ d b, execute d s=execute b s → All d b

theorem shape_real (s : Physical) (d : Table) :
    execute d s=see (save d) (translate shape s) := by
  simp only [execute,actual,see,moved]

theorem make_real (s : Rule) (d : Table) :
    execute d (translate make s)=see (save d) s := by
  simp only [execute,moved,actual,done,see]

theorem to_ideal {s : Physical} (h : Exact s) : Good (translate shape s) := by
  intro x y e
  have u : execute (fill x) s=execute (fill y) s := by
    rw [shape_real,shape_real,saved,saved,e]
  have k := h _ _ u
  rwa [all_iff,saved,saved] at k

theorem to_real {s : Rule} (h : Good s) : Exact (translate make s) := by
  intro d b e
  rw [make_real,make_real] at e
  exact future (h _ _ e)

theorem first {k : Bool → Rule}
    (h : see x (fork q k)=see y (fork q k)) :
    lamp q x=lamp q y ∧ see x (k (lamp q x))=see y (k (lamp q x)) := by
  simp only [see,logBits,List.cons.injEq] at h
  refine ⟨h.1,?_⟩
  conv => rhs; rw [h.1]
  exact h.2

end Xinghan.Marked.Listen.Hear
