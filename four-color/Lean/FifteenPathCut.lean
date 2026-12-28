import FifteenPathSplit
import FifteenEchoChords

/-!
在一条路径上同时翻动连续一段。至少 2e+1 个问题必须察觉。下面的计数只对相邻比较或单独一位使用，不要求预排顺序。
-/
namespace Xinghan.Marked.Contact.Span.Echo.Local
open Q
variable {n : Nat}

variable {l k r : Nat}
def ordered (q : Link) := q.1=0 ∨ q.2=q.1+1
def line (s : List Link) := ∀ q ∈ s, ordered q

def piece (l r : Nat) : Word n := fun a => decide (l<a.val+1 ∧ a.val+1≤r)

theorem piece_pos {p} (m : r≤n) :
    wire (piece (n:=n) l r) p = decide (l<p ∧ p≤r) := by
  unfold wire
  split
  · rename_i h
    simp [piece,show p-1+1=p by omega]
  simp [show ¬ (l<p ∧ p≤r) by omega]

theorem piece_high (a : l<r) (b : r≤n) : piece l r ≠ zero n := by
  intro g
  have f := piece_pos (p:=r) (l:=l) b
  rw [g,decide_eq_true (by omega)] at f
  simp [wire,zero] at f

def touch (l r : Nat) (q : Link) :=
  if (l<q.1 ∧ q.1≤r) ∨ (l<q.2 ∧ q.2≤r) then 1 else 0
def atGap (k : Nat) (q : Link) := if q=(k,k+1) then 1 else 0

def bill (f : Link → Nat) : List Link → Nat
  | [] => 0
  | q::l => f q + bill f l

theorem bill_limit (l r) (s : List Link) : bill (touch l r) s ≤ s.length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons q s ih =>
    rw [bill,List.length_cons]
    have p : touch l r q ≤ 1 := by unfold touch;split <;> omega
    omega

theorem bill_dominates (b : r≤n) (s : List Link) :
    hits (piece (n:=n) l r) s ≤ bill (touch l r) s := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons q s ih =>
    rw [bill,hits]
    apply Nat.add_le_add _ ih
    rw [ask,piece_pos b,piece_pos b]
    unfold touch
    split
    · cases (_ ^^ _) <;> decide
    next a =>
      simp [decide_eq_false (not_or.mp a).1,decide_eq_false (not_or.mp a).2]


theorem add_touch (a : l<k) (b : k<r) {q : Link} (h : ordered q) :
    touch l k q+touch k r q=touch l r q+atGap k q := by
  unfold ordered at h
  unfold touch atGap
  simp only [Prod.ext_iff]
  split <;> split <;> split <;> split <;> omega

theorem add_bill (a : l<k) (b : k<r) {s : List Link} (h : line s) :
    bill (touch l k) s+bill (touch k r) s=bill (touch l r) s+bill (atGap k) s := by
  induction s with
  | nil => rfl
  | cons q s ih =>
    have g := add_touch a b (h q (by simp))
    have m := ih (fun r u => h r (by simp [u]))
    simp only [bill];omega

def inside (l r : Nat) (q : Link) :=
  if l<q.1 ∧ q.1<r ∧ q.2=q.1+1 then 1 else 0

theorem add_gap (a : l<k) (s : List Link) :
    bill (inside l (k+1)) s = bill (inside l k) s + bill (atGap k) s := by
  induction s with
  | nil => rfl
  | cons q s ih =>
    have g : inside l (k+1) q=inside l k q + atGap k q := by
      unfold inside atGap
      simp only [Prod.ext_iff]
      split <;> split <;> split <;> omega
    simp only [bill];omega

theorem divide (b : r≤n) (s : List Link) :
    hits (piece (n:=n) l r) s + bill (inside l r) s ≤ bill (touch l r) s := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons q s ih =>
    have m := bill_dominates (l:=l) b [q]
    simp only [hits,bill,Nat.add_zero] at m
    have g : (ask (piece (n:=n) l r) q).toNat + inside l r q ≤ touch l r q := by
      unfold inside
      split
      next p =>
        simp [ask,piece_pos b,touch,p.1,show q.1≤r by omega,
          show l<q.2 by omega,show q.2≤r by omega]
      exact m
    simp only [hits,bill];omega

end Xinghan.Marked.Contact.Span.Echo.Local
