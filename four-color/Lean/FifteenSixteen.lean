import FifteenSpan

/-!
十六顶点实例。三张盘、四条横档。固定 15,1,4 为 1,ω,ω²，
把 23 作为自由边。16 与 18 在每一份相容记录中都不同，
但拿走一个点后，哪怕同时生出任意多个新盘，仍不能用允许的读法区分它们。
-/

namespace Xinghan.Marked
open Q

def mono16 (i : Nat) : Powers 1 := .cons i .nil

def before16 : Cloud 1 := [(mono16 1,1),(mono16 3,exp .a)]
def after16 : Cloud 1 := [(mono16 1,exp .a),(mono16 2,1)]

def axis16 : Points 1 → Q
  | .cons t .nil => t

def first16 (_ : Points 1) := exp .a
def other16 (v : Points 1) := exp .a + axis16 v

theorem pin16 (t : Q) :
    cloudAt before16 (.cons t .nil) =
      1 * exp .b * t * exp .a * (t+exp .a) * (t+exp .a) * exp .a := by
  rcases t with _|(_|_|_) <;> rfl

theorem join16 (v : Points 1) :
    cloudAt after16 v = cloudAt before16 v * (first16 v + other16 v) := by
  match v with
  | .cons t .nil => rcases t with _|(_|_|_) <;> rfl

theorem apart16 (v : Points 1) (h : cloudAt before16 v ≠ 0) :
    first16 v ≠ other16 v := by
  revert h
  match v with
  | .cons t .nil => rcases t with _|(_|_|_) <;> decide

theorem after16_rows : reducedRows after16 := by
  constructor
  · simp [after16,mono16]
  intro p c m
  simp only [after16,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with h|h <;> cases h <;> simp [mono16,underFour,one_nz]

theorem after16_hidden : hiddenAt after16 1 := by
  constructor
  · intro p c m
    simp only [after16,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with h|h <;> cases h <;> simp [mono16,underFour,wt]
  intro p c m g
  simp only [after16,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with h|h
  · cases h; simp [mono16,wt] at g
  cases h
  exact .inr rfl

theorem blocked16 :
    sameFuture (tagged (cloudAt before16) first16) (tagged (cloudAt before16) other16) 1 :=
  future_of_hidden (common_row join16) after16_hidden

theorem before16_ok :
    response (cloudAt before16) (fun _ => 1) = 1 ∧
    response (cloudAt before16) first16 = 1 ∧
    response (cloudAt before16) (twinDot first16) = 0 := by decide

theorem after16_threshold {a : (Points 1 → Q) → Prop} (h : Actual a) :
    thresholdAt after16 a 2 := by
  have e : (fun p => axis16 p) = nmul (mono16 1) := by
    funext p
    match p with
    | .cons t .nil => simp [nmul,mono16,axis16,raisedQ]
  have b : a axis16 := by
    rw [show axis16 = _ from e]
    exact h.axes _ rfl
  have w : hitsAt after16 a 2 := by
    refine ⟨[axis16,first16],rfl,?_,by decide⟩
    intro f m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact b
    exact h.next
  intro d
  constructor
  · intro q
    apply Nat.le_of_not_gt
    intro u
    exact (hidden_iff h after16_rows).mp after16_hidden (actual_pad h q (by omega))
  exact actual_pad h w

end Xinghan.Marked
