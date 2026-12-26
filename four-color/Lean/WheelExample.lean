import Kempe
import Transport

/-!
# 同一五轮上的五次真实换位

把 p、q、r、s、t 依次放在凸五边形顶点，中心连接五点。删去中心后，
只保留五条边。以下证明每一步都在这张固定图上重算连通分量。
这个例子不满足所有色对都有阻挡路的必要条件。
-/

namespace Xinghan.WheelExample

open Xinghan.Kempe

inductive V where
  | p | q | r | s | t
  deriving DecidableEq

open V

def next : V → V
  | p => q
  | q => r
  | r => s
  | s => t
  | t => p

abbrev second (i : V) := next (next i)
abbrev turn (i : V) := next (second i)
abbrev prev (i : V) := next (turn i)

theorem next_five (i : V) : next (next (next (next (next i)))) = i := by
  cases i <;> rfl

theorem cycle_ne (i : V) :
    next i ≠ i ∧ second i ≠ i ∧ turn i ≠ i ∧ prev i ≠ i := by
  cases i <;> simp [prev, turn, second, next]

def E (i j : V) : Prop := j = next i ∨ i = next j

def wheel := adjoin E (fun _ => True)

theorem neighbors {i j : V} (e : Adj E i j) : j = next i ∨ j = prev i := by
  have h : E i j := e.elim id Or.symm
  rcases h with h | h
  · exact .inl h
  · exact .inr (by rw [h]; exact (next_five j).symm)

def A : Color := (false,false)
def B : Color := (false,true)
def C : Color := (true,false)
def D : Color := (true,true)

def initial : V → Color
  | p | r => A
  | q => B
  | s => C
  | t => D

theorem initial_proper : Proper E initial := by
  have h : ∀ i, initial i ≠ initial (next i) := by
    intro i
    cases i <;> simp [next,initial,A,B,C,D]
  rintro i j (h'|h')
  · rw [h']
    exact h i
  · rw [h']
    exact (h j).symm

/-- 在以 i 为起点的读法里，颜色依次为 a b a d e。 -/
structure Shape (c : V → Color) (i : V) (a b d e : Color) : Prop where
  pos0 : c i = a
  pos1 : c (next i) = b
  pos2 : c (second i) = a
  pos3 : c (turn i) = d
  pos4 : c (prev i) = e
  ab : a ≠ b
  ad : a ≠ d
  ae : a ≠ e
  bd : b ≠ d
  be : b ≠ e
  de : d ≠ e

theorem start : Shape initial p A B C D := by
  constructor <;> simp [initial,prev,turn,second,next,A,B,C,D]

variable {c : V → Color} {i j : V} {a b d e : Color}

theorem singleton_link (iso : ∀ j, Adj E i j → ¬ Two c a b j) (path : Link E c a b i j) :
    j = i := by
  induction path with
  | start => rfl
  | step _ edge hz ih =>
    rw [ih] at edge
    exact (iso _ edge hz).elim

theorem switch_singleton (ci : c i = a) (iso : ∀ j, Adj E i j → ¬ Two c a b j) :
    switchAt E c a b i = fun j => if j = i then b else c j := by
  funext j
  unfold switchAt
  by_cases ji : j = i
  · subst j
    have root : Link E c a b i i := .start (.inl ci)
    rw [paint_in root,ci,flip_left,ite_eq_left rfl]
  · have outside : ¬ Link E c a b i j := fun w => ji (singleton_link iso w)
    rw [paint_out outside,ite_eq_right ji]

/-- 动作由当前位置与当前读数决定，不预先写死换色后的结果。 -/
noncomputable def move (c : V → Color) (i : V) : V → Color :=
  switchAt E c (c i) (c (turn i)) i

theorem move_proper (hc : Proper E c) (i : V) : Proper E (move c i) :=
  switchAt_proper hc _ _ _

theorem Shape.isolated (h : Shape c i a b d e) :
    ∀ j, Adj E i j → ¬ Two c a d j := by
  intro j e'
  rcases neighbors e' with j' | j'
  · rw [j']
    exact fun clash => clash.elim
      (fun t => h.ab (t.symm.trans h.pos1)) (fun t => h.bd (h.pos1.symm.trans t))
  · rw [j']
    exact fun clash => clash.elim
      (fun t => h.ae (t.symm.trans h.pos4)) (fun t => h.de (t.symm.trans h.pos4))

theorem Shape.move_exact (h : Shape c i a b d e) :
    move c i = fun j => if j = i then d else c j := by
  unfold move
  rw [h.pos0,h.pos3]
  exact switch_singleton h.pos0 h.isolated

theorem Shape.advance (h : Shape c i a b d e) :
    Shape (move c i) (turn i) d e b a := by
  obtain ⟨n1,n2,n3,n4⟩ := cycle_ne i
  have re0 : move c i i = d := by simp [h.move_exact]
  have re1 : move c i (next i) = b := by simp only [h.move_exact,ite_eq_right n1,h.pos1]
  have re2 : move c i (second i) = a := by simp only [h.move_exact,ite_eq_right n2,h.pos2]
  have re3 : move c i (turn i) = d := by simp only [h.move_exact,ite_eq_right n3,h.pos3]
  have re4 : move c i (prev i) = e := by simp only [h.move_exact,ite_eq_right n4,h.pos4]
  refine ⟨re3,re4,?_,?_,?_,h.de,h.bd.symm,h.ad.symm,h.be.symm,h.ae.symm,h.ab.symm⟩
  · simpa only [turn,second,next_five] using re0
  · simpa only [turn,second,next_five] using re1
  · simpa only [prev,turn,second,next_five] using re2

theorem Shape.uses_all (h : Shape c i a b d e) (k : Color) : ∃ j, c j = k := by
  have hd : Distinct c i (next i) (turn i) (prev i) := by
    constructor
    · rw [h.pos0,h.pos1]; exact h.ab
    · rw [h.pos0,h.pos3]; exact h.ad
    · rw [h.pos0,h.pos4]; exact h.ae
    · rw [h.pos1,h.pos3]; exact h.bd
    · rw [h.pos1,h.pos4]; exact h.be
    · rw [h.pos3,h.pos4]; exact h.de
  rcases hd.covers k with x|x|x|x
  · exact ⟨_,x.symm⟩
  · exact ⟨_,x.symm⟩
  · exact ⟨_,x.symm⟩
  · exact ⟨_,x.symm⟩

def Occupied (c : V → Color) : Prop :=
  Proper E c ∧ ∀ k, ¬ Proper wheel (insertColor c k)

theorem Shape.occupied (h : Shape c i a b d e) (hc : Proper E c) :
    Occupied c := by
  refine ⟨hc,?_⟩
  intro k colored
  obtain ⟨j,hj⟩ := h.uses_all k
  exact (insert_iff.mp colored).2 j trivial hj

/-- 每步起点都向前转三格。五次依序为 p、s、q、t、r。 -/
noncomputable def lap (c : V → Color) : V → Color :=
  move (move (move (move (move c p) s) q) t) r

theorem Shape.lap_end (h : Shape c p a b d e) : Shape (lap c) p d e b a :=
  h.advance.advance.advance.advance.advance

theorem lap_occupied (h : Shape c p a b d e) (hc : Proper E c) :
    Occupied c ∧
    Occupied (move c p) ∧
    Occupied (move (move c p) s) ∧
    Occupied (move (move (move c p) s) q) ∧
    Occupied (move (move (move (move c p) s) q) t) ∧
    Occupied (lap c) := by
  have h₁ := move_proper hc p
  have h₂ := move_proper h₁ s
  have h₃ := move_proper h₂ q
  have h₄ := move_proper h₃ t
  have h₅ := move_proper h₄ r
  exact ⟨h.occupied hc, h.advance.occupied h₁, h.advance.advance.occupied h₂,
    h.advance.advance.advance.occupied h₃, h.advance.advance.advance.advance.occupied h₄,
    h.lap_end.occupied h₅⟩

/-- 色名按 A→C→B→D→A 循环。 -/
def cycleName (k : Color) : Color := (!k.1, k.2 ^^ k.1)

theorem five_steps : lap initial = cycleName ∘ initial := by
  have h := start.lap_end
  funext x
  cases x with
  | p => exact h.pos0
  | q => exact h.pos1
  | r => exact h.pos2
  | s => exact h.pos3
  | t => exact h.pos4

theorem names_differ : lap initial ≠ initial := by
  intro eq
  have same := congrFun eq p
  exact start.ad (same.symm.trans start.lap_end.pos0)

theorem twenty_steps : lap (lap (lap (lap initial))) = initial := by
  have h := start.lap_end.lap_end.lap_end.lap_end
  funext x
  cases x with
  | p => exact h.pos0
  | q => exact h.pos1
  | r => exact h.pos2
  | s => exact h.pos3
  | t => exact h.pos4

/-- 换一个问题，B 和 D 这对颜色之间根本没有从 q 到 t 的路。 -/
theorem q_isolated : ∀ j, Adj E q j → ¬ Two initial B D j := by
  intro j hj
  rcases neighbors hj with h | h <;> rw [h] <;>
    simp [Two,prev,turn,second,next,initial,A,B,D]

theorem bd_break : ¬ Link E initial B D q t := by
  intro w
  have eq := singleton_link q_isolated w
  contradiction

/-- 同一张图、同一个着色，从 q 开始交换 B、D 立即腾出 B 补中心。 -/
theorem alternative : Proper wheel (insertColor (switchAt E initial B D q) B) := by
  refine insert_iff.mpr ⟨switchAt_proper initial_proper B D q,?_⟩
  rw [switch_singleton (show initial q = B from rfl) q_isolated]
  intro j _
  cases j <;> simp [initial,A,B,C,D]

end Xinghan.WheelExample
