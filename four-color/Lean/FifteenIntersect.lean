import FifteenZipped
import FifteenFrame

/-!
让上下半部采用不同旋转。只用同一张图上 6 条物理边的相等条件恢复 8 个圆盘，
随后反向核对全部 30 条边。以下先允许四元素域的零值。
-/

namespace Xinghan.Marked
open Disk Q

def crossing : List Nat := [10,28,26,16,5,15,23,21,11,0,9,20,18,24,6,4,25,13,29,1,8,22,7,14,17,3,27,2,19,12]

theorem crossing_rotation : orientedMap crossing = true := by decide

def baseRead (f : Disk → Q) (e : Nat) := lineQ (dodecaLabel e) f

def rotatedRead (f : Disk → Q) (e : Nat) := baseRead f (saveEdge crossing e)

def together (f g : Disk → Q) :=
  ∀ i : Nat, i < 30 → baseRead f i = rotatedRead g i

def initialFour (x y : Q) : Disk → Q
  | B => y
  | _ => x

theorem meet_six {f g : Disk → Q} (h : together f g) :
    f = initialFour (f A) (f B) ∧ g = initialFour (f A + f B) (f A) := by
  have m4 : f A + 0 = g B + 0 := h 4 (by decide)
  have m10 : f D + 0 = g B + 0 := h 10 (by decide)
  have m26 : f C + 0 = g B + 0 := h 26 (by decide)
  have m15 : f A + (f B+0) = g A + 0 := h 15 (by decide)
  have m19 : f A + (f B+0) = g D + 0 := h 19 (by decide)
  have m2 : f A + (f B + (f C + (f D + 0))) = g C + 0 := h 2 (by decide)
  simp only [add0] at m4 m10 m26 m15 m19 m2
  rw [m26,m10,doubleQ,add0] at m2
  constructor
  · funext i
    cases i
    · rfl
    · rfl
    · exact m26.trans m4.symm
    · exact m10.trans m4.symm
  funext i
  cases i
  · exact m15.symm
  · exact m4.symm
  · exact m2.symm
  · exact m19.symm

def modelTag : Nat → P
  | 0 => .b
  | 1 => .z
  | 2 => .b
  | 3 => .a
  | 4 => .z
  | 5 => .a
  | 6 => .z
  | 7 => .a
  | 8 => .z
  | 9 => .a
  | 10 => .z
  | 11 => .a
  | 12 => .a
  | 13 => .z
  | 14 => .b
  | 15 => .b
  | 16 => .b
  | 17 => .b
  | 18 => .b
  | 19 => .b
  | 20 => .b
  | 21 => .b
  | 22 => .z
  | 23 => .a
  | 24 => .a
  | 25 => .z
  | 26 => .z
  | 27 => .a
  | 28 => .a
  | 29 => .z
  | _ => .z

def paint (x y : Q) : P → Q
  | .z => x
  | .a => y
  | .b => x+y

theorem tag_proper : Proper dodecaNet modelTag := by
  have t : test dodecaNet modelTag = 1 := by decide
  intro v m
  rw [test] at t
  split at t
  next e => unfold passes; exact of_decide_eq_true (List.all_eq_true.mp e v m)
  exact False.elim (one_nz t.symm)

def checkLine (x y : Q) (e : Nat) :=
  decide (baseRead (initialFour x y) e = paint x y (modelTag e) ∧
    rotatedRead (initialFour (x+y) x) e = paint x y (modelTag e))

set_option maxHeartbeats 2000000 in
theorem check_thirty (x y : Q) : (List.range 30).all (checkLine x y) = true := by
  rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> decide

theorem paint_eq (x y : Q) {e : Nat} (m : e < 30) :
    baseRead (initialFour x y) e = paint x y (modelTag e) ∧
    rotatedRead (initialFour (x+y) x) e = paint x y (modelTag e) :=
  of_decide_eq_true (List.all_eq_true.mp (check_thirty x y) e (List.mem_range.mpr m))

theorem together_iff (f g : Disk → Q) :
    together f g ↔ f = initialFour (f A) (f B) ∧ g = initialFour (f A + f B) (f A) := by
  refine ⟨meet_six,?_⟩
  rintro ⟨a,b⟩ i m
  have z := paint_eq (f A) (f B) m
  exact (congrArg (fun p => baseRead p i) a).trans
    (z.1.trans (z.2.symm.trans (congrArg (fun p => rotatedRead p i) b.symm)))

theorem meet_any (x y : Q) : together (initialFour x y) (initialFour (x+y) x) :=
  (together_iff _ _).mpr ⟨rfl,rfl⟩

def goodPair (x y : Q) := x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y

def fullHalf (p : Disk → Q) :=
  fourCups.all (fun i => decide (p i ≠ 0)) && fiveRows.all (fun l => decide (lineQ l p ≠ 0))

theorem full_iff (x y : Q) : fullHalf (initialFour x y) = true ↔ goodPair x y := by
  unfold goodPair
  rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> decide

theorem pair_switch {x y : Q} (h : goodPair x y) : goodPair (x+y) x := by
  obtain ⟨u,v,z⟩ := h
  refine ⟨fun t => z ((add_eq_dark _ _).mp t),u,?_⟩
  intro e
  have q := congrArg (fun i => x+i) e
  simp only [← assocQ,doubleQ,zero_add] at q
  exact v q

theorem valid_joint {f g : Disk → Q} (h : together f g) :
    (fullHalf f && fullHalf g) = true ↔ goodPair (f A) (f B) := by
  obtain ⟨a,b⟩ := meet_six h
  rw [Bool.and_eq_true]
  constructor
  · intro t
    apply (full_iff _ _).mp
    rw [← a]; exact t.1
  intro p
  rw [a,b]
  exact ⟨(full_iff _ _).mpr p,(full_iff _ _).mpr (pair_switch p)⟩

end Xinghan.Marked
