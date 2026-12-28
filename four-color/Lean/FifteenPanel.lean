import FifteenHandle

/-!
30 个顶点，45 条边。七条横档，四个起始盘。两份相同的封口放一点全为零。
只将另一半的实边按一个二阶旋转重排，仍然只允许放一点。
-/

namespace Xinghan.Marked
open Disk Q

def panelNet : List (Star Nat) :=
  [(39,35,37), (27,29,31), (43,40,41), (30,18,17), (20,22,25),
  (4,0,8), (35,26,25), (41,38,39), (20,7,6), (5,7,10),
  (19,1,4), (30,32,33), (9,11,14), (38,29,28), (24,26,28),
  (24,11,10), (27,15,14), (37,36,44), (0,2,6), (8,5,12),
  (42,34,33), (21,2,3), (13,15,17), (12,9,16), (16,13,19),
  (21,34,23), (36,22,23), (44,42,43), (1,18,3), (40,32,31)]

def panelTag : Nat → List Disk
  | 0 => [B]
  | 1 => [B]
  | 2 => [A]
  | 3 => [B,D]
  | 4 => [B,C]
  | 5 => [B]
  | 6 => [A,B]
  | 7 => [A]
  | 8 => [C]
  | 9 => [C]
  | 10 => [A,B]
  | 11 => [B]
  | 12 => [B,C]
  | 13 => [B,C]
  | 14 => [B,C]
  | 15 => [C]
  | 16 => [B]
  | 17 => [B]
  | 18 => [D]
  | 19 => [C]
  | 20 => [B]
  | 21 => [A,B,D]
  | 22 => [A,B]
  | 23 => [A]
  | 24 => [A]
  | 25 => [A]
  | 26 => [A,B]
  | 27 => [B]
  | 28 => [B]
  | 29 => [A]
  | 30 => [B,D]
  | 31 => [A,B]
  | 32 => [B]
  | 33 => [D]
  | 34 => [B,D]
  | 35 => [B]
  | 36 => [B]
  | 37 => [A,B]
  | 38 => [A,B]
  | 39 => [A]
  | 40 => [A]
  | 41 => [B]
  | 42 => [B]
  | 43 => [A,B]
  | 44 => [A]
  | _ => []

def panelRows := [[A,B],[B],[B,C],[A,B],[B,D],[A,B,D],[D]]

def halfTurn : List Nat := [36,35,22,25,37,42,23,34,44,40,33,32,43,38,31,29,41,28,26,39,21,20,2,6,30,3,18,27,17,15,24,14,11,10,7,1,0,4,13,19,9,16,5,12,8]

def reverseTag (i : Nat) := panelTag (halfTurn[i]?.getD 45)

def panelOriented (r : List Nat) :=
  decide (r.length = 45) && decide r.Nodup && r.all (· < 45) &&
  panelNet.all (fun t =>
    let g := fun (i : Nat) => r[i]?.getD 45
    let z := onThree g t
    decide (z ∈ panelNet ∨ (z.2.1,z.2.2,z.1) ∈ panelNet ∨ (z.2.2,z.1,z.2.1) ∈ panelNet))

theorem panel_oriented : panelOriented halfTurn = true ∧
    halfTurn.map (fun i => halfTurn[i]?.getD 45) = List.range 45 := by decide

theorem panel_ports : fits panelNet panelTag panelRows = true ∧
    fits panelNet reverseTag panelRows = true := by decide

theorem panel_used : used fourCups panelRows := by
  intro l _ i _
  cases i <;> decide

def clearFour : Disk → Nat := fun _ => 0

theorem same_at_seed (i : Disk) :
    degreeZero fourCups panelRows (raiseAt i clearFour) ∧
    doubled fourCups panelRows (raiseAt i clearFour) = 0 := by
  have t : degreeZero fourCups panelRows (raiseAt i clearFour) := by cases i <;> rfl
  refine ⟨t,?_⟩
  rw [closed_coefficient _ (by decide) _ panel_used _ t]
  cases i <;> rfl

theorem same_anywhere (l : List Disk) : pulse fourCups panelRows clearFour l = 0 := by
  induction l with
  | nil => exact pulse_zero _ _ _
  | cons i l ih =>
    have h : i ∈ fourCups := by cases i <;> decide
    rw [show i::l=[i]++l by rfl,pulse_add,pulse_dot (by decide) _ _ h,
      (same_at_seed i).2,ih,zero_add]

def panelLeft (x y : Q) : Disk → Q
  | A => x
  | B => y
  | C => x+y
  | D => x

def panelRight (x y : Q) : Disk → Q
  | A => x+y
  | B => y
  | C => x
  | D => x+y

def panelTogether (f g : Disk → Q) :=
  ∀ e : Nat, e < 45 → lineQ (panelTag e) f = lineQ (reverseTag e) g

theorem panel_cancel {x y z : Q} (h : x+y=z) : y = x+z := by
  rw [← h,← assocQ,doubleQ,zero_add]

theorem panel_six {f g : Disk → Q} (h : panelTogether f g) :
    f = panelLeft (f A) (f B) ∧ g = panelRight (f A) (f B) := by
  have a0 : f B+0=g B+0 := h 0 (by decide)
  have a2 : f A+0=g A+(g B+0) := h 2 (by decide)
  have a3 : f B+(f D+0)=g A+0 := h 3 (by decide)
  have a4 : f B+(f C+0)=g A+(g B+0) := h 4 (by decide)
  have a7 : f A+0=g B+(g D+0) := h 7 (by decide)
  have a29 : f A+0=g C+0 := h 29 (by decide)
  simp only [add0] at a0 a3 a29
  simp only [add0,← a0] at a2 a4 a7
  have ga : g A = f A+f B := by
    exact (panel_cancel ((plusQ (f B) (g A)).trans a2.symm)).trans (plusQ _ _)
  have fd : f D = f A := by
    rw [panel_cancel a3,ga,plusQ (f A),← assocQ,doubleQ,zero_add]
  have fc : f C = f A+f B := (panel_cancel (a4.trans a2.symm)).trans (plusQ _ _)
  have gd := (panel_cancel a7.symm).trans (plusQ _ _)
  constructor
  · funext i; cases i
    · rfl
    · rfl
    · exact fc
    · exact fd
  funext i; cases i
  · exact ga
  · exact a0.symm
  · exact a29.symm
  · exact gd

def panelCheck (x y : Q) (e : Nat) :=
  decide (lineQ (panelTag e) (panelLeft x y) = lineQ (reverseTag e) (panelRight x y))

set_option maxHeartbeats 3000000 in
theorem panel_join (x y : Q) : panelTogether (panelLeft x y) (panelRight x y) := by
  have z : (List.range 45).all (panelCheck x y) = true := by
    rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> decide
  intro e m
  exact of_decide_eq_true (List.all_eq_true.mp z e (List.mem_range.mpr m))

theorem panel_both (f g : Disk → Q) : panelTogether f g ↔
    f = panelLeft (f A) (f B) ∧ g = panelRight (f A) (f B) := by
  refine ⟨panel_six,?_⟩
  rintro ⟨u,v⟩
  exact u.symm ▸ (v.symm ▸ panel_join (f A) (f B))

def panelOK (f : Disk → Q) :=
  fourCups.all (fun i => decide (f i ≠ 0)) && panelRows.all (fun l => decide (lineQ l f ≠ 0))

theorem panel_nonzero (x y : Q) :
    (panelOK (panelLeft x y) && panelOK (panelRight x y)) = true ↔ goodPair x y := by
  unfold goodPair
  rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> decide

def countCup (f : Disk → Q) (i : P) := fourCups.countP (fun q => decide (f q ≠ exp i))
def countRung (f : Disk → Q) (i : P) :=
  panelRows.countP (fun r => decide (lineQ r f = exp i))

theorem panel_balance {x y : Q} (h : goodPair x y) (i : P) :
    (countCup (panelLeft x y) i = countRung (panelLeft x y) i + (if y = exp i then 1 else 0)) ∧
    (countCup (panelRight x y) i = countRung (panelRight x y) i + (if y = exp i then 1 else 0)) := by
  revert h
  unfold goodPair
  rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> cases i <;> decide

def panelBright (e : Nat) : Bool :=
  decide (lineQ (panelTag e) (panelLeft 1 (exp .a)) ≠ exp .a)

theorem thirty_bright : ((List.range 45).filter panelBright).length = 30 ∧
    panelBright 39 = true ∧ panelBright 35 = false ∧ panelBright 37 = true := by decide

theorem panel_dot (x y : Q) :
    lineQ (panelTag 39) (panelLeft x y) = x ∧ lineQ (reverseTag 39) (panelRight x y) = x := by
  simp [lineQ,reverseTag,halfTurn,panelLeft,panelRight,panelTag]

end Xinghan.Marked
