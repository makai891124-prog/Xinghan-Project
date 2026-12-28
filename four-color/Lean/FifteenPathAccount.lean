import FifteenPathBlock

/-!
一串零回答留下三个数。完全符合的词数、只动一组时完全符合的词数、恰在指定一组用过一次错误的词数。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

variable {s : Blocks n} {c : Spent n} {i j : Nat} {q : Link}
attribute [local instance] wordEq

/-- The cost of a history of zero answers, including its invariance on
    cosets of its kernel and its split by the group of each question. -/
structure Hist (s : Blocks n) (c : Spent n) : Prop where
  origin : c (zero n)=0
  shift : ∀ v w, c v=0 → c (diff v w)=c w
  part : ∀ j w, c w=c (keep s j w) + c (mute s j w)

theorem beginHist (s : Blocks n) : Hist s (fun _ => 0) :=
  ⟨rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem Hist.next (h : Hist s c) (g : confined s i q) :
    Hist s (step c q false) := by
  constructor
  · simp [step,ask_blank,h.origin]
  · intro v w z
    have k : c v=0 ∧ ask v q=false := by
      simp [step] at z
      exact z
    simp [step,h.shift _ _ k.1,two_links,k.2]
  intro j w
  simp only [step,muted g,kept g,h.part j w]
  by_cases z : i=j <;> simp [z] <;> omega

def clean (c : Spent n) : Spent n := fun w => if c w=0 then 1 else 0
def fixed (s : Blocks n) (c : Spent n) (i : Nat) : Spent n :=
  fun w => if c w=0 then alone s i w else 0
def spent (s : Blocks n) (c : Spent n) (i : Nat) : Spent n :=
  fun w => if c w=1 ∧ c (mute s i w)=0 then 1 else 0

theorem clean_step (c : Spent n) (q : Link) :
    clean (step c q false) = take (clean c) q := by
  funext w;cases h : ask w q <;> simp [step,clean,take,h]

theorem fixed_step (s : Blocks n) (c : Spent n) (q : Link) (i : Nat) :
    fixed s (step c q false) i = take (fixed s c i) q := by
  funext w;cases h : ask w q <;> simp [step,fixed,take,h]

theorem spent_step (g : confined s i q) (h : Hist s c) (j : Nat) (w : Word n) :
    spent s (step c q false) j w =
    take (spent s c j) q w + if i=j ∧ ask w q=true then clean c w else 0 := by
  simp only [step,spent,take,clean,muted g]
  by_cases z : i=j <;> cases a : ask w q <;> simp [z]
  have t := h.part j w
  split <;> split <;> omega

theorem positive (h : Hist s c) : 0 < amount n (clean c) := by
  have r := included (u:=clean c) (zero n)
  simp [clean,h.origin] at r
  exact r

theorem fixed_le (s : Blocks n) (c : Spent n) (i : Nat) :
    amount n (fixed s c i) ≤ amount n (clean c) := by
  apply mono
  intro w
  simp only [clean,fixed,alone]
  split <;> first | omega | (split <;> omega)

end Xinghan.Marked.Contact.Span.Echo.Local
