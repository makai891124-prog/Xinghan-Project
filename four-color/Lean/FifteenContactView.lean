import FifteenContact

/-!
只保留下一块能检测的区别。高度 1 或 2 上仅需知道
能否避开某个指定的非零读数。高度 0 只需避开 1。
-/

namespace Xinghan.Marked.Contact

open Q

inductive Kind where
  | silent
  | zero
  | one (line : Option P)
  | two (line : Option P)
  | three
  deriving DecidableEq, Repr

structure View where
  high : Prop
  second : P → Prop
  first : P → Prop
  base : Prop

def view (R : Signal) : View :=
  ⟨Can R 3 .z,Avoid R 2,Avoid R 1,Avoid R 0 .z⟩

def varies (c : Option P) (q : P) := c ≠ some q

def behavior : Kind → View
  | .silent => ⟨False,fun _ => False,fun _ => False,False⟩
  | .zero => ⟨False,fun _ => False,fun _ => False,True⟩
  | .one l => ⟨False,fun _ => False,varies l,True⟩
  | .two l => ⟨False,varies l,fun _ => True,True⟩
  | .three => ⟨True,fun _ => True,fun _ => True,True⟩

theorem different (q : P) : P.a + q ≠ q := by cases q <;> decide

theorem variation (f : P → Prop) (nonempty : ∃ p, f p) :
    ∃ c : Option P, (fun q => ∃ v, f v ∧ v ≠ q) = varies c := by
  by_cases s : ∃ q, ∀ v, f v → v = q
  · obtain ⟨q,h⟩ := s
    obtain ⟨p,m⟩ := nonempty
    refine ⟨some q,?_⟩
    funext target
    apply propext
    change (∃ v, f v ∧ v ≠ target) ↔ some q ≠ some target
    constructor
    · rintro ⟨v,r,d⟩ e
      exact d ((h v r).trans (Option.some.inj e))
    intro u
    exact ⟨p,m,fun e => u (congrArg some ((h p m).symm.trans e))⟩
  refine ⟨none,?_⟩
  funext q
  apply propext
  refine ⟨fun _ => by simp [varies],fun _ => ?_⟩
  apply Classical.byContradiction
  intro no
  apply s
  exact ⟨q,fun v m => Classical.byContradiction fun e => no ⟨v,m,e⟩⟩

theorem all_at {R : Signal} {k j : Int} {p : P} (h : Law R)
    (x : Can R k p) (u : j < k) : Avoid R j = fun _ => True := by
  funext q
  exact eq_true (lower h x u q)

theorem none_at {R : Signal} {k : Int} (h : ¬ ∃ p, Can R k p) :
    Avoid R k = fun _ => False := by
  funext q
  exact eq_false fun ⟨p,m,_⟩ => h ⟨p,m⟩

theorem finite_view {R : Signal} (h : Law R) : ∃ c, view R = behavior c := by
  unfold view
  by_cases top : Can R 3 .z
  · refine ⟨.three,?_⟩
    rw [eq_true top,all_at h top (show (2:Int)<3 by decide),
        all_at h top (show (1:Int)<3 by decide),eq_true (lower h top (show (0:Int)<3 by decide) .z)]
    rfl
  rw [eq_false top]
  by_cases two : ∃ p, Can R 2 p
  · obtain ⟨c,t⟩ := variation _ two
    have e : Avoid R 2 = varies c := t
    obtain ⟨p,m⟩ := two
    refine ⟨.two c,?_⟩
    rw [e,all_at h m (show (1:Int)<2 by decide),eq_true (lower h m (show (0:Int)<2 by decide) .z)]
    rfl
  rw [none_at two]
  by_cases one : ∃ p, Can R 1 p
  · obtain ⟨c,t⟩ := variation _ one
    have e : Avoid R 1 = varies c := t
    obtain ⟨p,m⟩ := one
    refine ⟨.one c,?_⟩
    rw [e,eq_true (lower h m (show (0:Int)<1 by decide) .z)]
    rfl
  rw [none_at one]
  by_cases base : Avoid R 0 .z
  · exact ⟨.zero,by rw [eq_true base];rfl⟩
  exact ⟨.silent,by rw [eq_false base];rfl⟩

noncomputable section
open Classical

def readLine (s : P → Prop) : Option P :=
  if ¬ s .z then some .z else if ¬ s .a then some .a else if ¬ s .b then some .b else none

def decode (v : View) : Kind :=
  if v.high then .three
  else if ∃ p, v.second p then .two (readLine v.second)
  else if ∃ p, v.first p then .one (readLine v.first)
  else if v.base then .zero else .silent

@[simp]
theorem recover_line (l : Option P) : readLine (varies l) = l := by
  rcases l with _|(_|_|_) <;> simp [readLine,varies]

@[simp]
theorem real_line (l : Option P) : ∃ p, varies l p := by
  rcases l with _|p
  · exact ⟨.z,by simp [varies]⟩
  exact ⟨.a+p,fun e => different p (Option.some.inj e).symm⟩

@[simp]
theorem unique (c : Kind) : decode (behavior c) = c := by
  cases c <;> simp [decode,behavior]

def kind (R : Signal) : Kind := decode (view R)

theorem total {R : Signal} (h : Law R) : view R = behavior (kind R) := by
  obtain ⟨c,e⟩ := finite_view h
  rw [kind,e,unique]

theorem same {R S : Signal} (h : Law R) (g : Law S) :
    kind R = kind S ↔ view R = view S :=
  ⟨fun m => by rw [total h,total g,m],fun m => congrArg decode m⟩

end

end Xinghan.Marked.Contact
