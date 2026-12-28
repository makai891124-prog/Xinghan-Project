import FifteenPanel

/-!
在三十点例上把锚取为第 39、35、37 边。另两根独立轴取 21、15。
同一侧重复时，固定锚后的权函数是下面的六项式。只给一边换接法后是常数。
-/

namespace Xinghan.Marked
open Disk Q

def twoPowers (u v : Nat) : Powers 2 := .cons u (.cons v .nil)
def twoValues (u v : Q) : Points 2 := .cons u (.cons v .nil)

def panelPoly : Cloud 2 :=
  [(twoPowers 1 1,1),(twoPowers 2 1,exp .b),(twoPowers 3 1,exp .a),
   (twoPowers 1 2,exp .b),(twoPowers 2 2,exp .a),(twoPowers 3 2,1)]

def pinnedPanel : Points 2 → Disk → Q
  | .cons u (.cons v .nil) => fun i => match i with
    | A => 1
    | B => exp .a
    | C => v
    | D => u + exp .b

def panelProduct (f : Disk → Q) := productQ (bundle fourCups clearFour panelRows) f

def bothProduct (f g : Disk → Q) :=
  let b := panelProduct f * panelProduct g
  b*b

theorem pinned_edge (u v : Q) :
    let f := pinnedPanel (twoValues u v)
    lineQ (panelTag 21) f = u ∧ lineQ (panelTag 15) f = v ∧
    lineQ (panelTag 39) f = 1 ∧ lineQ (panelTag 35) f = exp .a ∧
    lineQ (panelTag 37) f = exp .b := by
  rcases u with _|(_|_|_) <;> rcases v with _|(_|_|_) <;> decide

theorem pinned_complete (f : Disk → Q) (a : f A = 1) (b : f B = exp .a) :
    f = pinnedPanel (twoValues (lineQ (panelTag 21) f) (lineQ (panelTag 15) f)) := by
  funext i
  cases i
  · exact a
  · exact b
  · exact (add0 (f C)).symm
  change f D = (f A+(f B+(f D+0)))+exp .b
  rw [a,b,add0]
  rcases f D with _|(_|_|_) <;> rfl

set_option maxHeartbeats 2000000 in
theorem panel_poly (x : Points 2) : cloudAt panelPoly x =
    bothProduct (pinnedPanel x) (pinnedPanel x) := by
  match x with
  | .cons u (.cons v .nil) =>
    rcases u with _|(_|_|_) <;> rcases v with _|(_|_|_) <;> rfl

theorem panel_switched :
    bothProduct (panelLeft 1 (exp .a)) (panelRight 1 (exp .a)) = exp .b ∧
    echo (bothProduct (panelLeft 1 (exp .a)) (panelRight 1 (exp .a)) * 1) = 1 := by
  decide

theorem panel_leads : leading panelPoly 1 (twoPowers 3 2) 1 ∧ baseTop panelPoly 1 := by
  simp [leading,bounded,baseTop,panelPoly,twoPowers,wt,Bit,one_nz]
  constructor <;> rintro p c (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    simp [underFour,wt]

def panelLocation (f : Points 2 → Q) := ∃ e : Nat, e < 45 ∧
  f = fun x => lineQ (panelTag e) (pinnedPanel x)

theorem one_loc (e : Nat) (h : e < 45) :
    panelLocation (fun x => lineQ (panelTag e) (pinnedPanel x)) := ⟨e,h,rfl⟩

theorem pin_first : (fun x => lineQ (panelTag 21) (pinnedPanel x)) = nmul (twoPowers 1 0) := by
  funext x
  match x with
  | .cons u (.cons v .nil) =>
    exact (pinned_edge u v).1.trans (by simp [twoPowers,nmul,raisedQ])

theorem pin_second : (fun x => lineQ (panelTag 15) (pinnedPanel x)) = nmul (twoPowers 0 1) := by
  funext x
  match x with
  | .cons u (.cons v .nil) =>
    exact (pinned_edge u v).2.1.trans (by simp [twoPowers,nmul,raisedQ])

theorem pin_axes (p : Powers 2) (h : wt p = 1) : panelLocation (nmul p) := by
  match p with
  | .cons i (.cons j .nil) =>
    simp only [wt] at h
    by_cases a : i = 0
    · have b : j = 1 := by omega
      subst i j
      change panelLocation (nmul (twoPowers 0 1))
      rw [← pin_second]
      exact one_loc 15 (by decide)
    have w : i = 1 := by omega
    have r : j = 0 := by omega
    subst i j
    change panelLocation (nmul (twoPowers 1 0))
    rw [← pin_first]
    exact one_loc 21 (by decide)

theorem aff_all (l : List Disk) :
    Pay 2 1 (fun x => lineQ l (pinnedPanel x)) := by
  have c : Pay 2 1 (fun x => pinnedPanel x C) := by
    have k : (fun x => pinnedPanel x C) = nmul (twoPowers 0 1) := by
      rw [← pin_second]
      funext x
      exact (add0 _).symm
    rw [k]
    exact .full _ rfl
  have d : Pay 2 1 (fun x => pinnedPanel x D) := by
    have k : (fun x => pinnedPanel x D) = fun x => nmul (twoPowers 1 0) x + exp .b := by
      funext x
      match x with
      | .cons u (.cons v .nil) => simp [pinnedPanel,twoPowers,nmul,raisedQ]
    rw [k]
    exact .add (.full _ rfl) (pay_fixed 2 (exp .b))
  induction l with
  | nil => exact pay_fixed _ 0
  | cons i l ih =>
    change Pay 2 1 (fun x => pinnedPanel x i + lineQ l (pinnedPanel x))
    refine .add ?_ ih
    cases i with
    | A =>
      have q : (fun x => pinnedPanel x A) = fun _ => (1 : Q) := by
        funext x; match x with | .cons _ (.cons _ .nil) => rfl
      rw [q]; exact pay_fixed _ _
    | B =>
      have q : (fun x => pinnedPanel x B) = fun _ => exp .a := by
        funext x; match x with | .cons _ (.cons _ .nil) => rfl
      rw [q]; exact pay_fixed _ _
    | C => exact c
    | D => exact d

theorem panel_actual : Actual panelLocation := by
  refine ⟨?_,?_,?_,pin_axes⟩
  · rintro f ⟨e,_,rfl⟩
    exact aff_all _
  · refine ⟨39,by decide,?_⟩
    funext x
    match x with
    | .cons u (.cons v .nil) => exact (pinned_edge u v).2.2.1.symm
  · refine ⟨35,by decide,?_⟩
    funext x
    match x with
    | .cons u (.cons v .nil) => exact (pinned_edge u v).2.2.2.1.symm

theorem panel_threshold (j : Nat) : hitsAt panelPoly panelLocation j ↔ 2 ≤ j := by
  rw [exact_limit panel_actual panel_leads.1]
  exact ⟨fun t => t.2 panel_leads.2,fun k => ⟨by omega,fun _ => k⟩⟩

end Xinghan.Marked
