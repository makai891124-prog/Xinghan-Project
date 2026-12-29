import FifteenDiamondCost

/-!
每段在 A 上放一点，余数只需用零段的横边和端口补齐。所有点都放在不同边上。
直接由段数产生最省标记，完全不需要从一份合法着色反推。
-/
namespace Xinghan.Marked.Diamond

open Q Side

variable {i j k n r : Nat} {b c d : Edge → P} {t x y : P}

/-- One on A per block. At most two extra, on two distinct neutral edges. -/
def mark (m : Nat) : Edge → P
  | (i,A) => if i < m then .a else .z
  | (0,.Z) => if 1≤pad m then .a else .z
  | (0,port) => if 2≤pad m then .a else .z
  | _ => .z

theorem thin (n : Nat) : Thin (names (ring n)) (mark (n+1)) := by
  rintro ⟨i,s⟩ _
  cases i <;> cases s <;> simp [mark] <;> split <;> decide

theorem clean (m : Nat) : Clean m (mark m) := by
  intro i t
  rw [turn_eq]
  simp only [mark,ite_eq_left t]
  decide

theorem strip_eq (h : i<r) :
    mass (inside i ++ [(i,port)]) (mark r) = 1 + (if i=0 then pad r else 0) := by
  have w := (rounding r).2.1
  cases i with
  | zero =>
    have e : pad r = 0 ∨ pad r = 1 ∨ pad r=2 := by omega
    rcases e with d|d|d <;> simp [inside,mass,mark,h,d,dots]
  | succ i => simp [inside,mass,mark,h,dots]

theorem roster_mass (n : Nat) (d : Edge → P) :
    mass (roster (n+1)) d =
    mass (inside n ++ [(n,port)]) d + mass (roster n) d := by
  simp only [roster,bulk,ports,Branch.cost_right,mass]
  omega

theorem paid (h : n≤r) : mass (roster n) (mark r) =
    n + (if n=0 then 0 else pad r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [roster_mass,strip_eq h,ih (by omega)]
    cases n <;> simp <;> omega

theorem reaches (n : Nat) : mass (names (ring n)) (mark (n+1)) = target (n+1) := by
  rw [mass_perm (all_names n),paid (Nat.le_refl _),ite_eq_right (Nat.succ_ne_zero _)]
  exact (rounding _).1

theorem cheapest (n : Nat) : Cheapest (ring n) (mark (n+1)) := by
  constructor
  · apply (criterion _ _).mpr
    exact ⟨clean _,by rw [reaches]; exact (rounding _).2.2⟩
  intro d h
  rw [reaches]
  exact lower h

theorem exact_minimum (n : Nat) :
    Paired (ring n) ∧ NoLoop (ring n) ∧ NoBridge (ring n) ∧
    Cheapest (ring n) (mark (n+1)) ∧ Thin (names (ring n)) (mark (n+1)) ∧
    mass (names (ring n)) (mark (n+1)) = 3*((n+3)/3) :=
  ⟨paired n,no_loop n,bridgeless n,cheapest n,thin n,reaches n⟩

end Xinghan.Marked.Diamond
