import FifteenCutQuota

/-!
只移动整列。把多放的一点和一列空位配对，多放的两点和两列空位配对。这是总点数等于列数的整数内容。
-/
namespace Xinghan.Marked.Cut

open Wheel

abbrev A : Letter := (0,0)
abbrev B : Letter := (1,0)
abbrev C : Letter := (2,0)
abbrev D : Letter := (0,1)
abbrev E : Letter := (1,1)
abbrev F : Letter := (2,1)
abbrev G : Letter := (0,2)
abbrev H : Letter := (1,2)

def admissible (s : Strip) := ∀ p∈s, p.1≤2 ∧ p.2≤2 ∧ p.1+p.2≤3

theorem alphabet {s : Strip} (h : admissible s) {p} (m : p∈s) :
    p=A ∨ p=B ∨ p=C ∨ p=D ∨ p=E ∨ p=F ∨ p=G ∨ p=H := by
  obtain ⟨d,r⟩ := p
  have a := h _ m
  simp only [A,B,C,D,E,F,G,H,Prod.mk.injEq] at *
  omega

def lots (w : Strip) : Nat → Strip
  | 0 => []
  | n+1 => w ++ lots w n

theorem routes {s : Strip} {i} (q : flow s i=some i) (n : Nat) :
    flow (lots s n) i=some i := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lots,flow_join,q,ih]

theorem how_many (x : Letter) (w : Strip) (n : Nat) :
    List.count x (lots w n)=n*List.count x w := by
  induction n with
  | zero => simp [lots]
  | succ n ih => rw [lots,List.count_append,ih,Nat.succ_mul,Nat.add_comm]

def stock (b c d e f g h : Nat) : Strip :=
  lots [B] b ++ lots [C,A] c ++ lots [D] d ++ lots [E,A] e ++
  lots [F,A,A] f ++ lots [G,A] g ++ lots [H,A,A] h

def expand (s : Strip) : Strip :=
  stock (s.count B) (s.count C) (s.count D) (s.count E) (s.count F) (s.count G) (s.count H)

theorem debt {s : Strip} (h : admissible s) :
    shift s=(s.count C : Int)+s.count E+2*s.count F+s.count G+2*s.count H-s.count A := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have z := shift_join [x] s
    have m := ih (fun _ e => h _ (List.mem_cons_of_mem _ e))
    rw [List.singleton_append,m] at z
    rw [z]
    rcases alphabet h List.mem_cons_self with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [A,B,C,D,E,F,G,H,one_charge] <;> omega

theorem stock_ok (b c d e f g h : Nat) (p : Letter)
    (u : p∈stock b c d e f g h) : p=A ∨ p=B ∨ p=C ∨ p=D ∨ p=E ∨ p=F ∨ p=G ∨ p=H := by
  have part (w : Strip) (n : Nat) (l : p∈lots w n) : p∈w := by
    induction n with
    | zero => simp [lots] at l
    | succ n ih => exact (List.mem_append.mp l).elim id ih
  simp only [stock,List.mem_append] at u
  rcases u with ((((((x|x)|x)|x)|x)|x)|x) <;>
    have a := part _ _ x <;> simp at a <;> grind only

theorem stocked {s : Strip} (a : admissible s) (u : shift s=0) : s.Perm (expand s) := by
  apply List.perm_iff_count.mpr
  intro x
  have z := debt a
  by_cases e : x=A ∨ x=B ∨ x=C ∨ x=D ∨ x=E ∨ x=F ∨ x=G ∨ x=H
  · rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [expand,stock,List.count_append,how_many,A,B,C,D,E,F,G,H] at * <;>
      omega
  rw [List.count_eq_zero_of_not_mem (fun t => e (alphabet a t)),expand,
      List.count_eq_zero_of_not_mem (fun t => e (stock_ok _ _ _ _ _ _ _ _ t))]

end Xinghan.Marked.Cut
