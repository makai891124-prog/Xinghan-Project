import FifteenPriorSchedule

/-!
不必信任寻路程序。每个可达的全灭候选集记一个整数，空集至多为零，每条可能提问都满足一步不等式，初始整数就是任何见亮策略的费用下界。
-/
namespace Xinghan.Marked.Listen.Hear.Prior

open Q DASFoundations Tree Fee Faces Floor _root_.Xinghan.Marked.Listen.Hear.Task Mean

variable {x y z : State} {s : Physical} {p q : Probe} {d b : Table} {n m : Nat}
variable {v w : Face} {F G : Paint} {e a t r : Border} {l : List Border}
variable {g h j : Event} {U V : List Probe}
variable {L R T : List Border}
variable {W : Weights}

def Board (g : Event) := ∃ l,g=remain l
def Vacant (g : Event) := ∀ x, g x=true → False
def Clears (g : Event) (l : List Border) :=
  ∀ x,g x=true → ∃ e∈l,lamp (label e) x=true

def Bound (W : Weights) (V : Event → Int) :=
  (∀ g, Board g → Vacant g → V g≤0) ∧
  (∀ g, Board g → ∀ e : Border,V g≤mass W g+V (branch g (label e) false))

theorem start : Board (dimmed []) := ⟨[],rfl⟩

theorem onboard (q : Board g) (e : Border) : Board (branch g (label e) false) := by
  obtain ⟨l,rfl⟩ := q
  exact ⟨e::l,by rw [add_single (face_question e).2,(face_question e).2]⟩

theorem standard_path (g : Event) (u : Board g) : Clears g basis := by
  obtain ⟨l,rfl⟩ := u
  exact fun x h => (exact_hit.mpr Faces.spanning) x (only_b _ x h)

theorem first_zero : Clears g [] ↔ Vacant g := by
  simp [Clears,Vacant]

theorem next_clear : Clears g (e::l) ↔ Clears (branch g (label e) false) l := by
  constructor
  · intro k x p
    obtain ⟨r,i⟩ := Bool.and_eq_true_iff.mp p
    rcases (some_more ..).mp (k x r) with q|q
    · have v := of_decide_eq_true i
      rw [v] at q; cases q
    exact q
  intro a x k
  apply (some_more ..).mpr
  cases v : lamp (label e) x with
  | true => exact .inl rfl
  | false => exact .inr (a x (by simp [branch,v,k]))

theorem connects : Clears (dimmed []) l ↔ Connected l := by
  rw [← exact_hit]
  simp [Clears,dimmed,Detects]

theorem telescope {V : Event → Int} (r : Bound W V) (t : Board g) (p : Clears g l) :
    V g≤nextCost W g l := by
  induction l generalizing g with
  | nil => exact r.1 g t (first_zero.mp p)
  | cons e l ih =>
    rw [nextCost]
    exact Int.le_trans (r.2 _ t e)
      (Int.add_le_add_left (ih (onboard t e) (next_clear.mp p)) _)

theorem bound_any {V : Event → Int} (r : Bound W V) (u : Single s) (h : Wins s) :
    V (dimmed [])≤pay W s := by
  obtain ⟨l,_,k,p⟩ := min_route W
  exact Int.le_trans (telescope r start (connects.mpr k)) (p.2 s u h)

end Xinghan.Marked.Listen.Hear.Prior
