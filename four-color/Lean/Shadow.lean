import Std

/-!
五边界的抽象记录。这里没有图，特别没有声称这些记录能由同一张平面图实现。
只检验边界的等色关系、指定的分量摘要以及在其上做的双色换位。
-/
namespace Xinghan.Shadow

inductive Seat where
  | p | q | r | s | t
  deriving DecidableEq

open Seat

def next : Seat → Seat
  | p => q
  | q => r
  | r => s
  | s => t
  | t => p

theorem cycle (x : Seat) : next (next (next (next (next x)))) = x := by
  cases x <;> rfl

/-- 从物理位置 o 开始，以局部坐标 j 取位置。 -/
def atSeat (o : Seat) : Seat → Seat
  | p => o
  | q => next o
  | r => next (next o)
  | s => next (next (next o))
  | t => next (next (next (next o)))

theorem next_at (o j : Seat) : next (atSeat o j) = atSeat o (next j) := by
  cases j <;> first | rfl | exact cycle o

theorem reindex (o k j : Seat) : atSeat (atSeat o k) j = atSeat o (atSeat k j) := by
  cases j
  · rfl
  · exact next_at o k
  · exact (congrArg next (next_at o k)).trans (next_at o (next k))
  · exact (congrArg (fun x => next (next x)) (next_at o k)).trans
      ((congrArg next (next_at o (next k))).trans (next_at o (next (next k))))
  · exact (congrArg (fun x => next (next (next x))) (next_at o k)).trans
      ((congrArg (fun x => next (next x)) (next_at o (next k))).trans
        ((congrArg next (next_at o (next (next k)))).trans
          (next_at o (next (next (next k))))))

theorem at_p (i : Seat) : atSeat p i = i := by cases i <;> rfl

def back : Seat → Seat
  | p => p
  | q => t
  | r => s
  | s => r
  | t => q

theorem undo (o j : Seat) : atSeat (back o) (atSeat o j) = j := by
  rw [← reindex, show atSeat (back o) o = p by cases o <;> rfl, at_p]

theorem redo (o j : Seat) : atSeat o (atSeat (back o) j) = j := by
  rw [← reindex, show atSeat o (back o) = p by cases o <;> rfl, at_p]

inductive Ink where
  | A | B | C | D
  deriving DecidableEq

open Ink

abbrev Color := Bool × Bool
abbrev Word := Seat → Color

def raw : Seat → Ink
  | p | r => A
  | q => B
  | s => C
  | t => D

def injective {X Y : Type} (f : X → Y) : Prop := ∀ ⦃x y⦄, f x = f y → x = y

def dye : Ink → Color
  | A => (false,false)
  | B => (false,true)
  | C => (true,false)
  | D => (true,true)

def decode : Color → Ink
  | (false,false) => A
  | (false,true) => B
  | (true,false) => C
  | (true,true) => D

theorem dye_inj : injective dye := by
  have inv (i : Ink) : decode (dye i) = i := by cases i <;> rfl
  intro x y h
  exact (inv x).symm.trans ((congrArg decode h).trans (inv y))

/-- 对准 o 后正好读到 A B A C D，实际色名由 f 决定。 -/
structure Chart (w : Word) (o : Seat) (f : Ink → Color) : Prop where
  separate : injective f
  read : ∀ j, w (atSeat o j) = f (raw j)

def Allowed (w : Word) : Prop := ∃ o f, Chart w o f

def Merge (w : Word) (i : Seat) : Prop := w i = w (next (next i))

def Double (w : Word) : Prop := ∃ i j, i ≠ j ∧ Merge w i ∧ Merge w j

variable {o : Seat} {w : Word} {f : Ink → Color}

theorem Chart.rim (h : Chart w o f) (i : Seat) : w i ≠ w (next i) := by
  have diff (j : Seat) : raw j ≠ raw (next j) := by
    cases j <;> intro eq <;> cases eq
  generalize hx : atSeat (back o) i = j
  have eq : atSeat o j = i := hx ▸ redo o i
  rw [← eq, next_at, h.read, h.read]
  exact fun a => diff j (h.separate a)

theorem Chart.unique (h : Chart w o f) (i : Seat) : Merge w i ↔ i = o := by
  constructor
  · intro hi
    have only (j : Seat) (he : raw j = raw (next (next j))) : j = p := by
      cases j <;> first | rfl | cases he
    let j := atSeat (back o) i
    have eq : atSeat o j = i := redo o i
    unfold Merge at hi
    rw [← eq, next_at, next_at, h.read, h.read] at hi
    exact eq.symm.trans (congrArg (atSeat o) (only j (h.separate hi)))
  · rintro rfl
    exact (h.read p).trans (h.read r).symm

/-- 每一条对角线都能单独合并。 -/
theorem every_single (i : Seat) : ∃ u : Word, Allowed u ∧ Merge u i := by
  let u := fun j => dye (raw (atSeat (back i) j))
  have h : Chart u i dye := ⟨dye_inj,fun j => by simp only [u, undo]⟩
  exact ⟨u,⟨i,dye,h⟩,(h.unique i).mpr rfl⟩

theorem never_double (u : Word) (hu : Allowed u) : ¬ Double u := by
  obtain ⟨i,g,h⟩ := hu
  rintro ⟨a,b,ne,ha,hb⟩
  exact ne (((h.unique a).mp ha).trans ((h.unique b).mp hb).symm)

/-! 六对色类在五个位置上所留下的八个非空分量。 -/

inductive Part where
  | ab | bc | bd | cd
  | ac (other : Bool)
  | ad (other : Bool)

open Part

def pair : Part → Ink × Ink
  | ab => (A,B)
  | bc => (B,C)
  | bd => (B,D)
  | cd => (C,D)
  | ac _ => (A,C)
  | ad _ => (A,D)

def members : Part → List Seat
  | ab => [p,q,r]
  | bc => [q,s]
  | bd => [q,t]
  | cd => [s,t]
  | ac false => [p]
  | ac true => [r,s]
  | ad false => [r]
  | ad true => [t,p]

/-- 命名的分量不重叠，且覆盖这两种颜色的全部边界位置。 -/
def Covers (x y : Ink) (parts : List Part) : Prop :=
  (∀ m ∈ parts, pair m = (x,y)) ∧ (parts.flatMap members).Nodup ∧
  ∀ j, j ∈ parts.flatMap members ↔ raw j = x ∨ raw j = y

theorem covers :
    Covers A B [ab] ∧ Covers B C [bc] ∧ Covers B D [bd] ∧ Covers C D [cd] ∧
    Covers A C [ac false,ac true] ∧ Covers A D [ad false,ad true] := by
  have ha (j) : raw j = A ↔ j = p ∨ j = r := by cases j <;> simp [raw]
  have hb (j) : raw j = B ↔ j = q := by cases j <;> simp [raw]
  have hc (j) : raw j = C ↔ j = s := by cases j <;> simp [raw]
  have hd (j) : raw j = D ↔ j = t := by cases j <;> simp [raw]
  simp [Covers, members, pair, ha, hb, hc, hd, or_comm, or_left_comm]

def Bridge (a b : Ink) : Prop :=
  ∃ m i j, pair m = (a,b) ∧ i ∈ members m ∧ j ∈ members m ∧ raw i = a ∧ raw j = b

theorem six_bridges : Bridge A B ∧ Bridge B C ∧ Bridge B D ∧
    Bridge C D ∧ Bridge A C ∧ Bridge A D :=
  ⟨⟨ab,p,q,rfl,by simp [members],by simp [members],rfl,rfl⟩,
   ⟨bc,q,s,rfl,by simp [members],by simp [members],rfl,rfl⟩,
   ⟨bd,q,t,rfl,by simp [members],by simp [members],rfl,rfl⟩,
   ⟨cd,s,t,rfl,by simp [members],by simp [members],rfl,rfl⟩,
   ⟨ac true,r,s,rfl,by simp [members],by simp [members],rfl,rfl⟩,
   ⟨ad true,p,t,rfl,by simp [members],by simp [members],rfl,rfl⟩⟩

/-- 每对互补色中至少一边的全部分量是短连续弧。此处只陈述边界次序。 -/
def Short (m : Part) : Prop :=
  ∃ i, members m = [i] ∨ members m = [i,next i] ∨ members m = [i,next i,next (next i)]

theorem short_arcs : Short ab ∧ Short cd ∧ (∀ b, Short (ac b)) ∧ (∀ b, Short (ad b)) :=
  ⟨⟨p,.inr (.inr rfl)⟩,⟨s,.inr (.inl rfl)⟩,
    fun b => by cases b; exact ⟨p,.inl rfl⟩; exact ⟨r,.inr (.inl rfl)⟩,
    fun b => by cases b; exact ⟨r,.inl rfl⟩; exact ⟨t,.inr (.inl rfl)⟩⟩

/-- 从某个起点读一圈，m 占据完整前段，n 的所有位置都在剩余段内。 -/
def Apart (m n : Part) : Prop :=
  ∃ i rest, members m ++ rest = [i,next i,next (next i),next (next (next i)),
    next (next (next (next i)))] ∧ ∀ j ∈ members n, j ∈ rest

/-- 各互补色对的分量在边界上可以分段隔开。这并不构造盘内路径。 -/
theorem apart :
    Apart ab cd ∧ (∀ b, Apart (ac b) bd) ∧ (∀ b, Apart (ad b) bc) := by
  refine ⟨⟨p,[s,t],rfl,fun _ h => h⟩,?_,?_⟩
  · intro b
    cases b
    · exact ⟨p,[q,r,s,t],rfl,by simp [members]⟩
    · exact ⟨r,[t,p,q],rfl,by simp [members]⟩
  · intro b
    cases b
    · exact ⟨r,[s,t,p,q],rfl,by simp [members]⟩
    · exact ⟨t,[q,r,s],rfl,by simp [members]⟩

def flip (a b x : Ink) : Ink := if x = a then b else if x = b then a else x

theorem flip_back (a b x : Ink) : flip a b (flip a b x) = x := by
  by_cases e : x = a
  · subst x
    by_cases h : b = a <;> simp [flip,h]
  by_cases d : x = b
  · subst x; simp [flip,e]
  simp [flip,e,d]

theorem flip_inj (a b : Ink) : injective (flip a b) := by
  intro x y e
  exact (flip_back a b x).symm.trans ((congrArg (flip a b) e).trans (flip_back a b y))

/-- 仅在指定分量上交换它自己的那一对颜色。 -/
def paint (m : Part) (i : Seat) : Ink :=
  if i ∈ members m then flip (pair m).1 (pair m).2 (raw i) else raw i

/-- 对 AC 交换后改从 s 读；对 AD 交换后改从 r 读。 -/
def offset : Part → Seat
  | ac _ => s
  | ad _ => r
  | _ => p

def tau : Ink → Ink
  | A => C
  | B => D
  | C => B
  | D => A

def rev : Ink → Ink
  | A => D
  | B => C
  | C => A
  | D => B

theorem rev_tau (a : Ink) : rev (tau a) = a := by cases a <;> rfl
theorem tau_rev (a : Ink) : tau (rev a) = a := by cases a <;> rfl

theorem tau_inj : injective tau :=
  fun x y h => (rev_tau x).symm.trans ((congrArg rev h).trans (rev_tau y))

theorem rev_inj : injective rev :=
  fun x y h => (tau_rev x).symm.trans ((congrArg tau h).trans (tau_rev y))

def rename : Part → Ink → Ink
  | ac false => tau
  | ac true => flip A C ∘ tau
  | ad false => rev
  | ad true => flip A D ∘ rev
  | m => flip (pair m).1 (pair m).2

theorem rename_inj (m : Part) : injective (rename m) := by
  cases m with
  | ac b =>
    cases b
    · exact tau_inj
    · exact fun _ _ h => tau_inj (flip_inj A C h)
  | ad b =>
    cases b
    · exact rev_inj
    · exact fun _ _ h => rev_inj (flip_inj A D h)
  | ab | bc | bd | cd => exact flip_inj _ _

/-- 局部五个位置上的换位恒等式。只展开上面给出的表，不生成任何图。 -/
theorem normalize (m : Part) (j : Seat) :
    paint m (atSeat (offset m) j) = rename m (raw j) := by
  cases m with
  | ac b | ad b => cases b <;> cases j <;> rfl
  | ab | bc | bd | cd => cases j <;> rfl

def action (o : Seat) (f : Ink → Color) (m : Part) : Word :=
  fun i => f (paint m (atSeat (back o) i))

theorem Chart.action_at (h : Chart w o f) (m : Part) (j : Seat) :
    action o f m (atSeat o j) =
    if j ∈ members m then f (flip (pair m).1 (pair m).2 (raw j)) else w (atSeat o j) := by
  rw [h.read]
  unfold action
  rw [undo]
  unfold paint
  split <;> rfl

theorem Chart.closed (h : Chart w o f) (m : Part) :
    Chart (action o f m) (atSeat o (offset m)) (f ∘ rename m) := by
  constructor
  · exact fun _ _ e => rename_inj m (h.separate e)
  · intro j
    unfold action
    rw [reindex, undo, normalize]
    rfl

theorem no_escape (h : Chart w o f) (m : Part) :
    Allowed (action o f m) ∧ ¬ Double (action o f m) := by
  have ha : Allowed (action o f m) := ⟨_,_,h.closed m⟩
  exact ⟨ha,never_double _ ha⟩

/-- 只允许以上摘要中的动作，记录动作数。 -/
inductive Run : Nat → Word → Word → Prop
  | start (u : Word) : Run 0 u u
  | step {n : Nat} {u v : Word} {a : Seat} {g : Ink → Color}
      (path : Run n u v) (h : Chart v a g) (m : Part) : Run (n+1) u (action a g m)

theorem Run.stuck {n : Nat} {u : Word} (h : Allowed w) (path : Run n w u) :
    Allowed u ∧ ¬ Double u := by
  cases path with
  | start => exact ⟨h,never_double _ h⟩
  | step _ row m => exact no_escape row m

theorem tau_four (a : Ink) : tau (tau (tau (tau a))) = a := by cases a <;> rfl

/-- 五次在当前 p 上换 AC，合并的位置复原，实色按四循环重排。 -/
theorem return_five (h : Chart w o f) :
    ∃ g, Run 5 w g ∧ Chart g o (f ∘ tau) ∧ g o ≠ w o := by
  let m := ac false
  have h1 := h.closed m
  have h2 := h1.closed m
  have h3 := h2.closed m
  have h4 := h3.closed m
  have h5 := h4.closed m
  have path := (((((Run.start w).step h m).step h1 m).step h2 m).step h3 m).step h4 m
  have pos :
      atSeat (atSeat (atSeat (atSeat (atSeat o (offset m)) (offset m)) (offset m))
        (offset m)) (offset m) = o := by cases o <;> rfl
  have names :
      ((((f ∘ rename m) ∘ rename m) ∘ rename m) ∘ rename m) ∘ rename m = f ∘ tau := by
    funext x
    exact congrArg f (tau_four (tau x))
  rw [pos,names] at h5
  refine ⟨_,path,h5,?_⟩
  intro he
  have bad : C = A := h.separate (((h5.read p).symm.trans he).trans (h.read p))
  cases bad

end Xinghan.Shadow
