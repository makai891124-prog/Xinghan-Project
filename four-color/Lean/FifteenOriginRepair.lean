import FifteenOriginClose

/-!
一个临时标记不必把所有邻点分开。只要任意闭路经过相同标签边的次数都为偶数，所有冲突边就正好构成一个割。把割的一侧统一加一，即得到合法四色。
-/
namespace Xinghan.Marked.Moving

open Exchange Compass DASMobius

variable {S : Type} {A : S → S → Prop} {i j : S}
variable {n : Nat} {w v : S → S → Bool} {b : Bool} {p : Fin n → S}
variable [DecidableEq S] {c : S → Q}

def Loopless (A : S → S → Prop) := ∀ i j, A i j → i ≠ j
def Paint (A : S → S → Prop) (c : S → Q) := ∀ i j, A i j → c i ≠ c j
def Four (A : S → S → Prop) := ∃ c : S → Q, Paint A c

def allOn (i j : S) := decide (i ≠ j)
def defects (c : S → Q) := Compass.delta allOn (apart c)

theorem all_alt : Alt (@allOn S _) := by
  constructor
  · intro i; simp [allOn]
  intro i j; simp only [allOn,ne_comm]

theorem defects_alt (c : S → Q) : Alt (defects c) := delta_alt all_alt (apart_alt c)

theorem bad_edge (m : i ≠ j) : defects c i j = true ↔ c i = c j := by
  simp [defects,Compass.delta,allOn,m,apart_def]

def swapHalf (c : S → Q) (f : S → Bool) (i : S) :=
  if f i then c i + 1 else c i

omit [DecidableEq S] in
theorem no_fixed (q : Q) : q+1 ≠ q := by
  intro h
  have eq := congrArg (fun x => q+x) h
  change q+(q+1)=q+q at eq
  rw [← assocQ,doubleQ,zero_add] at eq
  exact one_nz eq

omit [DecidableEq S] in
theorem same_flip (a b : Q) (p : a ≠ b) : a+1 ≠ b+1 := by
  intro z
  have g := congrArg (fun q : Q => q+1) z
  change a+1+1 = b+1+1 at g
  rw [assocQ,assocQ,doubleQ,add0,add0] at g
  exact p g

theorem repair (g : Loopless A) {f : S → Bool} (h : Solves A (defects c) f) :
    Paint A (swapHalf c f) := by
  intro i j e
  have k := bad_edge (c := c) (g _ _ e)
  rw [← h i j e] at k
  unfold swapHalf
  cases a : f i <;> cases b : f j <;> simp [a,b] at k ⊢
  · exact k
  · rw [k]; exact Ne.symm (no_fixed _)
  · rw [k]; exact no_fixed _
  exact same_flip _ _ k

theorem fixed_control (g : Loopless A) (h : Paint A c) :
    Solves A (defects c) (fun _ => false) := by
  intro i j e
  simp [defects,Compass.delta,allOn,g _ _ e,apart_def,h _ _ e]

theorem four_iff_sign (g : Loopless A) (u : BothWays A) :
    Four A ↔ ∃ c, Sound A (defects c) := by
  constructor
  · rintro ⟨c,p⟩
    exact ⟨c,solved (fixed_control g p)⟩
  rintro ⟨c,p⟩
  obtain ⟨f,t⟩ := (orientation u (defects_alt c)).mp p
  exact ⟨swapHalf c f,repair g t⟩

end Xinghan.Marked.Moving
