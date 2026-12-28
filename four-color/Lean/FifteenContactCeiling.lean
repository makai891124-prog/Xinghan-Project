import FifteenContactSchedule

/-!
预排 k 问最多区分 k+3 个等权候选。分三组，每组选一个代表，组内超出一个的正确答案要由一个实际分开的位置支付。
-/
namespace Xinghan.Marked.Contact.Fault

def sum (f : Kind → Nat) :=
  f .silent + f .zero +
  (f mid + f a + f b + f c) +
  (f top + f u + f v + f w + f .three)

def hit (x y : Kind) := if x=y then 1 else 0
def word (s : List Kind) (x : Kind) := s.map (ask x)

theorem identical {x y s} (h : dist x y s = 0) : word s x = word s y := by
  unfold word
  induction s with
  | nil => rfl
  | cons q s ih =>
    simp only [dist] at h
    have eq : ask x q = ask y q := by
      by_cases t : ask x q = ask y q
      · exact t
      have f : fee q (ask x q) 1 y=1 := by simp [fee,Ne.symm t]
      omega
    rw [List.map_cons,List.map_cons,eq,ih (by omega)]

theorem charge (s : List Kind) (d : List Bool → Kind) (x y : Kind) :
    hit (d (word s y)) y ≤ hit (d (word s x)) y + dist x y s := by
  by_cases h : dist x y s = 0
  · rw [h,identical h]; exact Nat.le_refl _
  unfold hit
  split <;> omega

theorem one_low (t : Kind) : hit t .silent + hit t .zero ≤ 1 := by
  cases t <;> simp [hit]

theorem one_middle (t : Kind) : hit t mid + hit t a + hit t b + hit t c ≤ 1 := by
  cases t with
  | one l =>
    cases l with
    | none => decide
    | some i => cases i <;> decide
  | _ => exact Nat.zero_le _

theorem one_high (t : Kind) : hit t top + hit t u + hit t v + hit t w + hit t .three ≤ 1 := by
  cases t with
  | two l =>
    cases l with
    | none => decide
    | some i => cases i <;> decide
  | one _ => exact Nat.zero_le _
  | _ => decide

/-- The decoder can also include an arbitrary class-independent random tape,
    held fixed for all eleven rows. -/
theorem ceiling (s : List Kind) (d : List Bool → Kind) :
    sum (fun x => hit (d (word s x)) x) ≤ 3+s.length := by
  have m := quota s
  have f := one_low (d (word s .silent))
  have g := one_middle (d (word s mid))
  have h := one_high (d (word s top))
  have h0 := charge s d top u
  have h1 := charge s d top v
  have h2 := charge s d top w
  have h3 := charge s d top .three
  have h4 := charge s d mid a
  have h5 := charge s d mid b
  have h6 := charge s d mid c
  have h7 := charge s d .silent .zero
  unfold sum8 at m
  simp only [sum]
  omega

def decodeFive : List Bool → Kind
  | [false,false,false,false,true] => a
  | [false,false,false,true,false] => b
  | [false,false,false,true,true] => c
  | [false,true,true,true,true] => u
  | [true,false,true,true,true] => v
  | [true,true,false,true,true] => w
  | [true,true,true,true,true] => top
  | _ => .silent

theorem reached :
    sum (fun x => hit (decodeFive (word [a,b,c,u,v] x)) x) = 8 := by decide

end Xinghan.Marked.Contact.Fault
