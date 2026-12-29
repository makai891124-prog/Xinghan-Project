import FifteenSectorSearch

/-!
多个球面组使用同一串真实边。不可见的边让该组归零，可见的边翻动对应分量的奇偶位。按目标倒读同一串位置。
-/
namespace Xinghan.Marked.Sector

variable {α ι σ : Type}

def startAt [DecidableEq σ] (z : σ) : ι → σ → Bool :=
  fun _ w => decide (w=z)

def mix (v w : ι → σ → Bool) : ι → σ → Bool :=
  fun i s => v i s ^^ w i s

abbrev Move (α ι σ : Type) := α → ι → Option (σ → σ)
variable (m : Move α ι σ)
def pull (e : α) (v : ι → σ → Bool) : ι → σ → Bool :=
  fun i s => match m e i with
             | none => false
             | some f => v i (f s)

def collect (rows : List ι) (target : ι → σ) (v : ι → σ → Bool) :=
  parity (fun i => v i (target i)) rows

theorem mix_sum (rows : List ι) (target : ι → σ) (v w : ι → σ → Bool) :
    collect rows target (mix v w) =
    (collect rows target v ^^ collect rows target w) := by
  induction rows with
  | nil => rfl
  | cons i rows ih =>
    unfold collect at *
    rw [parity,parity,parity,ih]
    exact interchange _ _ _ _

theorem mix_zero (rows : List ι) (target : ι → σ) :
    collect rows target (fun _ _ => false)=false := by
  unfold collect
  induction rows <;> simp_all [parity]

variable [DecidableEq σ]

def machine (z : σ) (rows : List ι) (target : ι → σ) : Search α (ι → σ → Bool) where
  start := startAt z
  nil := fun _ _ => false
  add := mix
  step := pull m
  test := collect rows target
  preserves := by
    intro e v w; funext i s;cases h : m e i <;> simp [pull,mix,h]
  killed := by
    intro e;funext i s;cases h : m e i <;> simp [pull,h]
  additive := mix_sum _ _
  reads_null := mix_zero _ _

def checkOne (m : Move α ι σ) (z : σ) (i : ι) : List α → σ → Bool
  | [],s => decide (s=z)
  | e::l,s => match m e i with
    | none => false
    | some f => checkOne m z i l (f s)

theorem all_rows (z : σ) (rows : List ι) (target : ι → σ) (l : List α) :
    (machine m z rows target).test ((machine m z rows target).read l) =
    parity (fun i => checkOne m z i l (target i)) rows := by
  have one (i : ι) (s : σ) :
      (machine m z rows target).read l i s=checkOne m z i l s := by
    induction l generalizing s with
    | nil => rfl
    | cons e l ih =>
      change pull m e ((machine m z rows target).read l) i s=_
      cases h : m e i <;> simp [pull,h,checkOne,ih]
  change collect _ _ _=_
  unfold collect; simp only [one]


theorem search_iff (z : σ) (rows : List ι) (target : ι → σ)
    (cols : Nat → (ι → σ → Bool) → Prop)
    (h : layer (machine m z rows target) cols) (d : Nat) :
    (∃ v, cols d v ∧ collect rows target v=true) ↔
      ∃ l : List α, l.length=d ∧ parity (fun i => checkOne m z i l (target i)) rows=true := by
  have t := nonzero_layer h d
  simp only [all_rows] at t
  exact t

end Xinghan.Marked.Sector
