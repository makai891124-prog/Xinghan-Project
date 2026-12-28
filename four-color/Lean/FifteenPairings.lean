import FifteenOptic

/-!
固定十种摆法。在行和列之间换回列的坐标。八种错位仅用两条实边排除。
对角由 same_anywhere，半转由 panel_six、panel_balance 和 orbit_dot。
具体嵌入、曲面解释和有理式复算见同目录说明。
-/

namespace Xinghan.Marked
open Disk Q

def panelFrames : List (List Nat) :=
  [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44],
   [9,5,11,10,12,13,14,15,16,1,17,18,19,0,3,2,4,6,7,8,27,24,29,28,30,31,32,21,33,34,20,23,22,25,26,40,38,41,42,43,36,44,35,37,39],
   [35,38,26,28,39,36,25,22,37,42,23,34,44,40,33,32,43,31,29,41,20,24,7,10,21,6,2,30,3,18,27,17,15,14,11,0,5,8,1,4,13,19,9,16,12],
   [5,0,7,6,8,9,10,11,12,13,14,15,16,1,17,18,19,3,2,4,24,20,26,25,27,28,29,30,31,32,21,33,34,23,22,38,35,39,40,41,42,43,36,44,37],
   halfTurn,
   [1,13,18,17,19,0,3,2,4,5,6,7,8,9,10,11,12,14,15,16,21,30,34,33,20,23,22,24,25,26,27,28,29,31,32,36,42,44,35,37,38,39,40,41,43],
   [38,40,29,31,41,35,28,26,39,36,25,22,37,42,23,34,44,33,32,43,24,27,11,14,20,10,7,21,6,2,30,3,18,17,15,5,9,12,0,8,1,4,13,19,16],
   [40,42,32,33,43,38,31,29,41,35,28,26,39,36,25,22,37,23,34,44,27,30,15,17,24,14,11,20,10,7,21,6,2,3,18,9,13,16,5,12,0,8,1,4,19],
   [42,36,34,23,44,40,33,32,43,38,31,29,41,35,28,26,39,25,22,37,30,21,18,3,27,17,15,24,14,11,20,10,7,6,2,13,1,19,9,16,5,12,0,8,4],
   [13,9,15,14,16,1,17,18,19,0,3,2,4,5,6,7,8,10,11,12,30,27,32,31,21,33,34,20,23,22,24,25,26,28,29,42,40,43,36,44,35,37,38,39,41]]

def relativeTable : List (List Nat) :=
  [[0,9,2,5,4,3,6,7,8,1],
   [1,0,7,3,6,9,8,4,2,5],
   [2,7,0,6,3,4,5,9,1,8],
   [3,5,6,0,2,1,7,8,4,9],
   [4,6,5,2,0,8,9,1,3,7],
   [5,1,4,9,8,0,2,6,7,3],
   [6,8,3,7,1,2,0,5,9,4],
   [7,4,1,8,9,6,3,0,5,2],
   [8,2,9,4,5,7,1,3,0,6],
   [9,3,8,1,7,5,4,2,6,0]]

def panelPivot : List Nat := [4,7,5,8,0,2,9,1,3,6]

def frameAt (i : Nat) := panelFrames[i]?.getD []
def relativeAt (i j : Nat) := (relativeTable[i]?.getD [])[j]?.getD 10
def pivotAt (i : Nat) := panelPivot[i]?.getD 10
def physical (r : List Nat) (i : Nat) := r[i]?.getD 45
def framedTag (i e : Nat) := panelTag (physical (frameAt i) e)

def conflict30 (k a b : Nat) :=
  decide (a < 45 ∧ b < 45 ∧ panelTag a = [B] ∧ (panelTag b = [A,B] ∨ panelTag b = [A]) ∧
    framedTag k a = framedTag k b)

def noFit30 (k : Nat) := [(5,6),(0,31),(20,26),(0,7)].any fun e => conflict30 k e.1 e.2

theorem panel_frames : panelFrames.length = 10 ∧ panelFrames.all panelOriented = true ∧
    frameAt 0 = List.range 45 ∧ frameAt 4 = halfTurn := by decide

theorem blocked_eight {k : Nat} (h : k < 10) (a : k ≠ 0) (b : k ≠ 4) :
    noFit30 k = true := by
  have u : (List.range 10).all (fun i => decide (i = 0 ∨ i = 4) || noFit30 i) = true := by decide
  have z := List.all_eq_true.mp u k (List.mem_range.mpr h)
  simpa [a,b] using z

theorem conflict_fails {f g : Disk → Q} {k : Nat} (v : panelOK f = true) (n : noFit30 k = true)
    (h : ∀ e : Nat, e < 45 → lineQ (panelTag e) f = lineQ (framedTag k e) g) : False := by
  obtain ⟨⟨a,b⟩,_,e⟩ := List.any_eq_true.mp n
  obtain ⟨i,j,l,r,s⟩ := of_decide_eq_true e
  have same := (h a i).trans ((congrArg (fun x => lineQ x g) s).trans (h b j).symm)
  have ab := (Bool.and_eq_true _ _).mp v
  have ma : f A ≠ 0 := of_decide_eq_true (List.all_eq_true.mp ab.1 A (by decide))
  have md : lineQ [A,B] f ≠ 0 := of_decide_eq_true (List.all_eq_true.mp ab.2 [A,B] (by decide))
  rw [l] at same
  rcases r with r|r
  · rw [r] at same
    simp only [lineQ,add0] at same
    exact ma ((panel_cancel ((plusQ _ _).trans same.symm)).trans (doubleQ _))
  rw [r] at same
  simp only [lineQ,add0] at same
  exact md (by simp [lineQ,same])

def pairRule (i j : Nat) :=
  let k := relativeAt i j
  decide (k < 10 ∧ (k=0 ↔ i=j) ∧ (k=4 ↔ j=pivotAt i)) &&
    decide ((frameAt j).map (physical (frameAt k)) = frameAt i)

set_option maxHeartbeats 3000000 in
theorem panel_table : (List.range 10).all (fun i => (List.range 10).all (pairRule i)) = true := by
  decide

theorem pivot_inverse (i : Nat) (h : i < 10) :
    pivotAt i < 10 ∧ pivotAt i ≠ i ∧ pivotAt (pivotAt i) = i := by
  have t : (List.range 10).all (fun j => decide
      (pivotAt j < 10 ∧ pivotAt j ≠ j ∧ pivotAt (pivotAt j) = j)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp t i (List.mem_range.mpr h))

theorem frame_covers (i : Nat) (m : i < 10) (e : Nat) (b : e < 45) :
    (frameAt i).length = 45 ∧ e ∈ frameAt i := by
  have g : (List.range 10).all (fun j => decide ((frameAt j).length = 45) &&
      (List.range 45).all (fun a => decide (a ∈ frameAt j))) = true := by decide
  have q := List.all_eq_true.mp g i (List.mem_range.mpr m)
  rw [Bool.and_eq_true] at q
  exact ⟨of_decide_eq_true q.1,of_decide_eq_true (List.all_eq_true.mp q.2 e (List.mem_range.mpr b))⟩

theorem table_at {i j : Nat} (a : i < 10) (b : j < 10) :
    (relativeAt i j < 10 ∧ (relativeAt i j = 0 ↔ i=j) ∧ (relativeAt i j = 4 ↔ j = pivotAt i)) ∧
      (frameAt j).map (physical (frameAt (relativeAt i j))) = frameAt i := by
  have q := List.all_eq_true.mp (List.all_eq_true.mp panel_table i (List.mem_range.mpr a)) j
    (List.mem_range.mpr b)
  unfold pairRule at q
  dsimp only at q
  rw [Bool.and_eq_true] at q
  exact ⟨of_decide_eq_true q.1,of_decide_eq_true q.2⟩

theorem panel_exclude {i j : Nat} (a : i < 10) (b : j < 10)
    {f g : Disk → Q} (v : panelOK f = true)
    (h : ∀ e : Nat, e < 45 → lineQ (framedTag j e) f = lineQ (framedTag i e) g) :
    i = j ∨ j = pivotAt i := by
  obtain ⟨⟨k,u,w⟩,hh⟩ := table_at a b
  by_cases x : i = j
  · exact .inl x
  by_cases y : j = pivotAt i
  · exact .inr y
  exfalso
  refine conflict_fails (g := g) v (blocked_eight k (mt u.mp x) (mt w.mp y)) ?_
  intro r m
  obtain ⟨l,t⟩ := frame_covers j b r m
  obtain ⟨e,s⟩ := List.mem_iff_getElem?.mp t
  have z : e < 45 := by
    by_cases n : e < (frameAt j).length
    · exact l ▸ n
    rw [List.getElem?_eq_none (by omega)] at s
    cases s
  have c : physical (frameAt j) e = r := by simp [physical,s]
  have d : physical (frameAt i) e = physical (frameAt (relativeAt i j)) r := by
    change ((frameAt i)[e]?).getD 45 = _
    rw [← hh,List.getElem?_map,s]
    rfl
  have res := h e z
  change lineQ (panelTag (physical (frameAt j) e)) f = lineQ (panelTag (physical (frameAt i) e)) g at res
  rw [c,d] at res
  exact res

end Xinghan.Marked
