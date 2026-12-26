import Transport

/-!
# 三层五边形

删点图有三圈，每圈五点。第 k 圈第 i 格编号为 5k+i。
往内连同格与前一格。第 15 点封住最内圈，另一个待补的中心在最外圈一侧。
以下是对一张固定图及两份给定着色的核验。
-/

namespace Xinghan.Corona

abbrev V := Fin 16
abbrev Color := Xinghan.Kempe.Color

def rim (i : V) : Prop := i.val < 5

instance : DecidablePred rim := fun i => inferInstanceAs (Decidable (i.val < 5))

/-- 每条边只写一个方向。 -/
def dart (i j : V) : Bool :=
  (i.val < 15 && j.val < 15 && i.val / 5 == j.val / 5 && (i.val + 1) % 5 == j.val % 5) ||
  (i.val < 10 && i.val / 5 + 1 == j.val / 5 &&
    (i.val % 5 == j.val % 5 || (i.val + 4) % 5 == j.val % 5)) ||
  (i.val / 5 == 2 && j.val == 15)

def E (i j : V) : Prop := (dart i j || dart j i) = true

instance : DecidableRel E := fun i j =>
  inferInstanceAs (Decidable ((dart i j || dart j i) = true))

theorem symm {i j : V} (e : E i j) : E j i := by
  rw [E,Bool.or_comm]
  exact e

theorem irr (i : V) : ¬ E i i := by
  simp [E,dart]
  omega

/-- 三个环同步向前移动两格，封口点不动。 -/
def rot (i : V) : V :=
  if hi : i.val < 15 then ⟨5 * (i.val / 5) + (i.val + 2) % 5,by omega⟩ else i

theorem rot_layer (i : V) : (rot i).val / 5 = i.val / 5 := by
  unfold rot
  split <;> simp <;> omega

theorem rot_residue (i : V) (hi : i.val < 15) :
    (rot i).val % 5 = (i.val + 2) % 5 := by
  simp [rot,hi]

theorem rot_dart (i j : V) : dart (rot i) (rot j) = dart i j := by
  apply Bool.eq_iff_iff.mpr
  simp only [dart, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    rot_layer]
  unfold rot
  split <;> split <;> simp <;> omega

theorem rot_edge (i j : V) : E (rot i) (rot j) ↔ E i j := by
  rw [E,E,rot_dart,rot_dart]

theorem rot_five (i : V) : rot (rot (rot (rot (rot i)))) = i := by
  have h : ∀ j : V, rot (rot (rot (rot (rot j)))) = j := by decide
  exact h i

theorem rot_injective : Function.Injective rot := by
  intro i j eq
  have h := congrArg (fun z => rot (rot (rot (rot z)))) eq
  exact (rot_five i).symm.trans (h.trans (rot_five j))

theorem rot_onto (i : V) : ∃ j, rot j = i := ⟨_,rot_five i⟩

theorem rot_rim (i : V) : rim (rot i) ↔ rim i := by
  have h := rot_layer i
  unfold rim
  omega

/-- 外到内依次为 01023、23101、02323，封口为 1。 -/
def initial (i : V) : Color :=
  match i.val with
  | 0 | 2 | 8 | 10 => (false,false)
  | 1 | 7 | 9 | 15 => (false,true)
  | 3 | 5 | 11 | 13 => (true,false)
  | _ => (true,true)

/-- 外到内依次为 01012、23201、10120，封口为 3。 -/
def alternative (i : V) : Color :=
  match i.val with
  | 0 | 2 | 8 | 11 | 14 => (false,false)
  | 1 | 3 | 9 | 10 | 12 => (false,true)
  | 4 | 5 | 7 | 13 => (true,false)
  | _ => (true,true)

/-- 对一个固定的函数，只需核对规定方向上的边。 -/
theorem proper_of_darts (c : V → Color) (check : ∀ i j, dart i j = true → c i ≠ c j) :
    Kempe.Proper E c := by
  intro i j e
  exact (Bool.or_eq_true_iff.mp e).elim (check i j) (fun h => Ne.symm (check j i h))

theorem initial_proper : Kempe.Proper E initial := by
  apply proper_of_darts
  decide

theorem alternative_proper : Kempe.Proper E alternative := by
  apply proper_of_darts
  decide

theorem filled :
    Kempe.Proper (Kempe.adjoin E rim) (Kempe.insertColor alternative (true,true)) := by
  refine Kempe.insert_iff.mpr ⟨alternative_proper,?_⟩
  unfold Kempe.Missing
  decide

end Xinghan.Corona
