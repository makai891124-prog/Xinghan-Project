import FifteenExchangePair

/-!
两个剩余因子给出二元交替形式。直接从系数递归推导。
-/
namespace Xinghan.Marked.Exchange

open Q Pivot Wide

variable {S : Type} [DecidableEq S]
variable {a b c d x y : S} {l k s t : List S} {ls gs : List (List S)}

def flag (v : Bool) : Q := if v then 1 else 0

theorem flag_xor (v w : Bool) : flag (v ^^ w) = flag v + flag w := by
  cases v <;> cases w <;> rfl

theorem flag_and (v w : Bool) : flag (v && w) = flag v * flag w := by
  cases v <;> cases w <;> rfl

theorem flag_inj (v : Bool) : decide (flag v = 1) = v := by
  cases v <;> rfl

def sees (l : List S) (a : S) := bit l (fun i => decide (a=i))

theorem at_slot (e : a ≠ b) (i j : S) :
    (if (a=i ∧ b=j) ∨ (a=j ∧ b=i) then (1:Q) else 0) =
      flag (decide (a=i)) * flag (decide (b=j)) +
      flag (decide (b=i)) * flag (decide (a=j)) := by
  by_cases h : a=i
  · subst i
    simp [flag,Ne.symm e]
  by_cases k : b=i
  · subst i
    simp [flag,e]
  simp [flag,h,k]

theorem second (ia : a ∈ s) (ib : b ∈ s) (e : a ≠ b) (i : S) (l : List S) :
    coefficient s [l] (raiseAt i (mark s a b)) =
      flag (decide (a=i))*flag (sees l b) + flag (decide (b=i))*flag (sees l a) := by
  rw [coefficient]
  induction l with
  | nil => simp [aggregate,sees,bit,flag]
  | cons j l ih =>
    rw [aggregate,two_slots ia ib e,at_slot e,ih,show sees (j::l) b = (decide (b=j) ^^ sees l b) from rfl,
        show sees (j::l) a = (decide (a=j) ^^ sees l a) from rfl,flag_xor,flag_xor,
        splash,splash,swapAdd]

def pair (u v : S → Bool) (a b : S) := ((u a && v b) ^^ (u b && v a))

theorem two_rows (ia : a ∈ s) (ib : b ∈ s) (e : a ≠ b) (l k : List S) :
    coefficient s [l,k] (mark s a b) = flag (pair (sees l) (sees k) a b) := by
  rw [coefficient,pair,flag_xor,flag_and,flag_and]
  induction l with
  | nil => simp [aggregate,sees,bit,flag]
  | cons i l ih =>
    rw [aggregate,second ia ib e,ih,show sees (i::l) b = (decide (b=i) ^^ sees l b) from rfl,
        show sees (i::l) a = (decide (a=i) ^^ sees l a) from rfl,flag_xor,flag_xor,
        spread,spread,swapAdd]


theorem link (p : Exact t s ls [l,k]) (ia : a ∈ s) (ib : b ∈ s) (e : a ≠ b) :
    light t s ls a b = pair (sees l) (sees k) a b := by
  have z := zeroes p.unique a b
  have h : degreeZero s [l,k] (mark s a b) := mark_total p.out ia ib e
  have w := (p.degree z).mpr h
  rw [light,← closed_coefficient _ p.unique _ p.input _ w,p.value _ z (positive _ _) w,
    closed_coefficient _ p.out _ p.cols _ h,two_rows ia ib e,flag_inj]

def TwoRows (s : List S) (w : S → S → Bool) : Prop :=
  ∃ u v : S → Bool, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → w a b = pair u v a b

theorem two_of_exact (p : Exact t s ls gs) (z : ls.length = 2*t.length + 2) :
    TwoRows s (light t s ls) := by
  have e := p.count
  match gs with
  | [l,k] => exact ⟨_,_,fun _ ia _ ib ne => link p ia ib ne⟩
  | [] | [_] | _::_::_::_ => simp at e; omega

end Xinghan.Marked.Exchange
