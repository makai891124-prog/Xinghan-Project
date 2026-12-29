import FifteenDiamondThree

/-!
对任意正段数和任意一份完整的点表，读数等于一当且仅当
每段带方向的斜边总和非零，且每条边只算一次的总点数能被三整除。
-/
namespace Xinghan.Marked.Diamond

open Q Side

variable {i j k n r : Nat} {b c d : Edge → P} {t x y : P}

theorem signal (n : Nat) (d : Edge → P) (t : Clean (n+1) d) :
    score (ring n) d = if charge (roster (n+1)) d = .z then 1 else 0 := by
  rw [on_ports,three_columns t (Nat.lt_succ_self _),read_add,read_add,
    piece_read,piece_read,piece_read,timesz,timesa,timesb,exp_zero,three]

theorem mass_perm {S : Type} {l s : List S} (p : l.Perm s) (u : S → P) :
    mass l u = mass s u := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [mass,mass,ih]
  | swap => simp only [mass]; omega
  | trans _ _ a b => exact a.trans b

theorem turns (s : List Edge) (d : Edge → P) :
    mass s d % 3 = 0 ↔ charge s d = .z := by
  rw [mass_mod]
  cases charge s d <;> decide

theorem criterion (n : Nat) (d : Edge → P) :
    score (ring n) d = 1 ↔ Clean (n+1) d ∧ mass (names (ring n)) d % 3 = 0 := by
  rw [mass_perm (all_names n),turns]
  by_cases h : Clean (n+1) d
  · rw [signal n d h]
    by_cases v : charge (roster (n+1)) d = .z
    · exact ⟨fun _ => ⟨h,v⟩,fun _ => ite_eq_left v⟩
    rw [ite_eq_right v]
    exact ⟨fun k => (one_nz k.symm).elim,fun p => (v p.2).elim⟩
  rw [on_ports,blocked h,read_zero]
  exact ⟨fun k => (one_nz k.symm).elim,fun p => (h p.1).elim⟩

theorem detects (n : Nat) (d : Edge → P) :
    score (ring n) d ≠ 0 ↔ Clean (n+1) d ∧ mass (names (ring n)) d % 3 = 0 :=
  (bit_ne (Z_bit _ (names_nodup _) _ (names_cover _) _)).trans (criterion n d)

end Xinghan.Marked.Diamond
