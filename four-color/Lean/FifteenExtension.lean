import FifteenIntersect

/-!
入口为三种不同颜色，顺序任意。对十二面体的任意一个顶点，
两半相容的内部圆盘赋值恰有一份，三种双色截面的半边欧拉数都是 1。
-/

namespace Xinghan.Marked
open Disk Q

def triGood (t : Star P) := distinct t.1 t.2.1 t.2.2

def onThree {E F : Type} (f : E → F) (v : Star E) : Star F := (f v.1,f v.2.1,f v.2.2)

def renameAt (t u : Star P) (i : P) :=
  if i = t.1 then u.1 else if i = t.2.1 then u.2.1 else u.2.2

theorem names_three (t : Star P) (h : triGood t) (i : P) :
    i = t.1 ∨ i = t.2.1 ∨ i = t.2.2 := by
  obtain ⟨j,k,l⟩ := t
  change distinct j k l at h
  cases j <;> cases k <;> cases l <;> cases i <;> simp_all [distinct]

theorem rename_three (t u : Star P) (h : triGood t) : onThree (renameAt t u) t = u := by
  obtain ⟨a,b,c⟩ := h
  simp [onThree,renameAt,Ne.symm a,c,Ne.symm b]

theorem three_inj {F : Type} (t : Star P) (h : triGood t) {p q : P → F}
    (e : onThree p t = onThree q t) : p = q := by
  simp only [onThree,Prod.mk.injEq] at e
  funext i
  rcases names_three t h i with rfl|rfl|rfl
  · exact e.1
  · exact e.2.1
  · exact e.2.2

theorem tri_transfer (t u : Star P) (h : triGood t) (g : triGood u) :
    ∃ x y, goodPair x y ∧ onThree (paint x y) t = onThree exp u := by
  let f := renameAt t u
  have a : onThree f t = u := rename_three t u h
  have b : onThree (renameAt u t ∘ f) t = onThree id t := by
    change onThree (renameAt u t) (onThree f t) = t
    rw [a,rename_three u t g]
  have r := three_inj t h b
  have inj (i j : P) (k : f i = f j) : i = j := by
    have q := congrArg (renameAt u t) k
    change (renameAt u t ∘ f) i = (renameAt u t ∘ f) j at q
    rw [r] at q
    exact q
  have z : distinct (f .z) (f .a) (f .b) :=
    ⟨fun e => (show P.z ≠ P.a by decide) (inj _ _ e),
     fun e => (show P.a ≠ P.b by decide) (inj _ _ e),
     fun e => (show P.b ≠ P.z by decide) (inj _ _ e)⟩
  have m : paint (exp (f .z)) (exp (f .a)) = exp ∘ f := by
    funext i
    cases i with
    | z => rfl
    | a => rfl
    | b => exact (add_eq_dark _ _).mp ((sum_zero_iff _ _ _).mpr z)
  refine ⟨exp (f .z),exp (f .a),⟨exp_nz _,exp_nz _,fun k => z.1 (Q.exp.inj k)⟩,?_⟩
  rw [m]
  exact congrArg (onThree exp) a

def jointAt (v : Star Nat) (u : Star P) (f g : Disk → Q) :=
  together f g ∧ (fullHalf f && fullHalf g) = true ∧
  onThree (baseRead f) v = onThree exp u

theorem physical_tag {v : Star Nat} (m : v ∈ dodecaNet) : triGood (onThree modelTag v) :=
  (sum_zero_iff _ _ _).mp (tag_proper v m)

theorem actual_read {v : Star Nat} (m : v ∈ dodecaNet) (x y : Q) :
    onThree (baseRead (initialFour x y)) v = onThree (paint x y) (onThree modelTag v) := by
  have h : dodecaNet.all (fun t => decide (t.1 < 30 ∧ t.2.1 < 30 ∧ t.2.2 < 30)) = true := by decide
  have t : v.1 < 30 ∧ v.2.1 < 30 ∧ v.2.2 < 30 := of_decide_eq_true (List.all_eq_true.mp h v m)
  simp only [onThree,(paint_eq x y t.1).1,(paint_eq x y t.2.1).1,(paint_eq x y t.2.2).1]

theorem unique_joint {v : Star Nat} (m : v ∈ dodecaNet) {u : Star P} (k : triGood u) :
    ∃ f g, jointAt v u f g ∧ ∀ f' g', jointAt v u f' g' → f' = f ∧ g' = g := by
  obtain ⟨x,y,n,h⟩ := tri_transfer _ _ (physical_tag m) k
  refine ⟨initialFour x y,initialFour (x+y) x,
    ⟨meet_any x y,(valid_joint (meet_any x y)).mpr n,(actual_read m x y).trans h⟩,?_⟩
  rintro f g ⟨j,_,t⟩
  obtain ⟨a,b⟩ := meet_six j
  have r := (congrArg (fun r => onThree (baseRead r) v) a).symm.trans t
  rw [actual_read m] at r
  have eq := three_inj _ (physical_tag m) (r.trans h.symm)
  have u0 : f A = x := congrFun eq .z
  have u1 : f B = y := congrFun eq .a
  rw [u0,u1] at a b
  exact ⟨a,b⟩

def eulerOne (f : Disk → Q) (j : P) :=
  fourCups.countP (fun i => decide (f i ≠ exp j)) =
    fiveRows.countP (fun l => decide (lineQ l f = exp j)) + 1

theorem four_balance {x y : Q} (h : goodPair x y) (j : P) :
    eulerOne (initialFour x y) j := by
  unfold eulerOne
  revert h
  unfold goodPair
  rcases x with _|(_|_|_) <;> rcases y with _|(_|_|_) <;> cases j <;> decide

theorem joint_euler {v : Star Nat} {u : Star P} {f g : Disk → Q}
    (h : jointAt v u f g) (j : P) : eulerOne f j ∧ eulerOne g j := by
  have z := (valid_joint h.1).mp h.2.1
  obtain ⟨a,b⟩ := meet_six h.1
  rw [a,b]
  exact ⟨four_balance z j,four_balance (pair_switch z) j⟩

end Xinghan.Marked
