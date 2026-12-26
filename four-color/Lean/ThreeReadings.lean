import BitMove
import FiberSize

/-!
# 三个一位投影与全部保持固定点的 Kempe 操作

任意两个不同颜色恰在一个投影上取值相同。换这个色对的非空完整分量，
会保持这一个投影。反过来，保留同一投影的合法着色经色名重排
回到 BitMove 的情形，有限支撑下可以在该投影层内互达。
-/

namespace Xinghan.BitFiber

open Xinghan.Boundary (Color Proper)
open Xinghan.Kempe (Two Link switchAt)

variable {V : Type} {E : V → V → Prop} {pin : V → Prop}
  {c d f : V → Color} {l : List V}

inductive Reading where
  | fst | snd | parity
  deriving DecidableEq

def rename (r : Reading) (a : Color) : Color :=
  match r with
  | .fst => a
  | .snd => (a.2,a.1)
  | .parity => (a.1 ^^ a.2,a.2)

theorem rename_twice (r : Reading) (a : Color) : rename r (rename r a) = a := by
  cases r <;> simp [rename]

theorem rename_inj (r : Reading) : Function.Injective (rename r) := by
  intro a b h
  simpa only [rename_twice] using congrArg (rename r) h

def projection (r : Reading) (c : V → Color) : V → Bool := mask (rename r ∘ c)

def Common (E : V → V → Prop) (pin : V → Prop) (c d : V → Color) : Prop :=
  Proper E c ∧ Proper E d ∧ Same pin c d ∧ ∃ r, projection r c = projection r d

def Actual (E : V → V → Prop) (pin : V → Prop) (c d : V → Color) : Prop :=
  Proper E c ∧ ∃ u a b, a ≠ b ∧ Two c a b u ∧
    (∀ v, Link E c a b u v → ¬ pin v) ∧ d = switchAt E c a b u

/-- 从合法着色出发，沿关系 R 做任意有限次操作，允许零次。 -/
inductive Chain (E : V → V → Prop) (R : (V → Color) → (V → Color) → Prop) :
    (V → Color) → (V → Color) → Prop
  | stay {c : V → Color} (hc : Proper E c) : Chain E R c c
  | next {c d f : V → Color} (step : R c d) (tail : Chain E R d f) : Chain E R c f

theorem rename_comp (r : Reading) (c : V → Color) : rename r ∘ (rename r ∘ c) = c :=
  funext fun _ => rename_twice _ _

theorem rename_proper (r : Reading) (hc : Proper E c) : Proper E (rename r ∘ c) :=
  fun u v e h => hc u v e (rename_inj r h)

theorem rename_same (r : Reading) (h : Same pin c d) :
    Same pin (rename r ∘ c) (rename r ∘ d) :=
  fun u p => congrArg (rename r) (h u p)

theorem rename_cell (r : Reading) :
    Cell E pin (rename r ∘ c) (rename r ∘ d) ↔
      Proper E d ∧ Same pin c d ∧ projection r d = projection r c := by
  constructor
  · rintro ⟨hd,same,eq⟩
    refine ⟨?_,fun i h => rename_inj r (same i h),eq⟩
    simpa only [rename_comp] using rename_proper r hd
  · rintro ⟨hd,same,eq⟩
    exact ⟨rename_proper r hd,rename_same r same,eq⟩

/-- 两个不同的读数合在一起足以恢复原色。 -/
theorem two_projections {r s : Reading} (diff : r ≠ s) {a b : Color}
    (hr : (rename r a).1 = (rename r b).1) (hs : (rename s a).1 = (rename s b).1) :
    a = b := by
  have fst (first : a.1 = b.1) (parity : (a.1 ^^ a.2) = (b.1 ^^ b.2)) : a = b := by
    rw [first] at parity
    exact Prod.ext first (by simpa using parity)
  have snd (second : a.2 = b.2) (parity : (a.1 ^^ a.2) = (b.1 ^^ b.2)) : a = b := by
    rw [second] at parity
    exact Prod.ext (by simpa using parity) second
  cases r <;> cases s
  · exact (diff rfl).elim
  · exact Prod.ext hr hs
  · exact fst hr hs
  · exact Prod.ext hs hr
  · exact (diff rfl).elim
  · exact snd hr hs
  · exact fst hs hr
  · exact snd hs hr
  · exact (diff rfl).elim

theorem projection_inj {r s : Reading} (diff : r ≠ s)
    (hr : projection r c = projection r d) (hs : projection s c = projection s d) :
    c = d :=
  funext fun i => two_projections (a := c i) (b := d i) diff (congrFun hr i) (congrFun hs i)

/-- 单看两色的名字，选出保持的读数。 -/
def pairReading (a b : Color) : Reading :=
  if a.1 = b.1 then .fst else if a.2 = b.2 then .snd else .parity

theorem pairReading_same (a b : Color) :
    (rename (pairReading a b) a).1 = (rename (pairReading a b) b).1 := by
  have opposite (i j : Bool) (h : i ≠ j) : i = !j := by
    cases i <;> cases j <;> simp_all
  unfold pairReading
  split
  next h => exact h
  next h =>
    split
    next k => exact k
    next k =>
      change (a.1 ^^ a.2) = (b.1 ^^ b.2)
      rw [opposite _ _ h,opposite _ _ k]
      simp

theorem pairReading_unique {a b : Color} (ab : a ≠ b) {r : Reading}
    (eq : (rename r a).1 = (rename r b).1) : r = pairReading a b :=
  Classical.byContradiction fun ne => ab (two_projections ne eq (pairReading_same a b))

/-- 起点确在所选两色中，在这一点检查投影就能读出两色是否同组。 -/
theorem switch_projection_iff (E : V → V → Prop) (r : Reading) {a b : Color} {u : V}
    (start : Two c a b u) :
    projection r c = projection r (switchAt E c a b u) ↔
      (rename r a).1 = (rename r b).1 := by
  constructor
  · intro eq
    have atU := congrFun eq u
    change (rename r (c u)).1 =
      (rename r (Kempe.paint c a b (Link E c a b u) u)).1 at atU
    rw [Kempe.paint_in (show Link E c a b u u from .start start)] at atU
    rcases start with h | h
    · rwa [h,Kempe.flip_left] at atU
    · rw [h,Kempe.flip_right] at atU
      exact atU.symm
  · intro same
    funext v
    change (rename r (c v)).1 =
      (rename r (Kempe.paint c a b (Link E c a b u) v)).1
    by_cases h : Link E c a b u v
    · rw [Kempe.paint_in h]
      rcases h.ends with eq | eq
      · rw [eq,Kempe.flip_left]
        exact same
      · rw [eq,Kempe.flip_right]
        exact same.symm
    · rw [Kempe.paint_out h]

/-- 非空完整分量的非平凡换位，恰好保持一个投影。 -/
theorem Actual.unique_projection (h : Actual E pin c d) :
    ∃ r, projection r c = projection r d ∧
      ∀ s, projection s c = projection s d → s = r := by
  obtain ⟨_,u,a,b,ab,start,_,rfl⟩ := h
  exact ⟨pairReading a b,(switch_projection_iff E _ start).mpr (pairReading_same a b),
    fun s hs => pairReading_unique ab ((switch_projection_iff E s start).mp hs)⟩

theorem Actual.common (h : Actual E pin c d) : Common E pin c d := by
  obtain ⟨r,hr,_⟩ := h.unique_projection
  obtain ⟨hc,u,a,b,_,_,free,rfl⟩ := h
  have proper : Kempe.Proper E c := fun {_ _} e => hc _ _ e
  refine ⟨hc,fun i j e => Kempe.switchAt_proper proper a b u e,?_,r,hr⟩
  intro v p
  exact Kempe.paint_out (fun w => free v w p)

/-- 把一个第一位固定的动作沿同一色名置换搬回原图。 -/
theorem Step.actual_rename (r : Reading) (hc : Proper E c) (h : Step E pin c d) :
    Actual E pin (rename r ∘ c) (rename r ∘ d) := by
  obtain ⟨u,_,free,rfl⟩ := h
  let a : Color := (mask c u,false)
  let b : Color := (mask c u,true)
  refine ⟨rename_proper r hc,u,rename r a,rename r b,?_,?_,?_,?_⟩
  · intro e
    have bad : false = true := congrArg Prod.snd (rename_inj r e)
    contradiction
  · have start : Two c a b u := (two_mask c _ u).mpr rfl
    exact start.imp (congrArg (rename r)) (congrArg (rename r))
  · exact fun v link => free v ((Kempe.link_relabel_iff (rename_inj r) E c a b u v).mp link)
  · exact (Kempe.switchAt_relabel (rename_inj r) E c a b u).symm

theorem Chain.append {R : (V → Color) → (V → Color) → Prop}
    (left : Chain E R c d) (right : Chain E R d f) : Chain E R c f := by
  induction left with
  | stay => exact right
  | next step _ ih => exact .next step (ih right)

/-- 每一步都保持指定投影。下面的等价把单个投影层刻画成这种操作的可达类。 -/
def Within (E : V → V → Prop) (pin : V → Prop) (r : Reading)
    (c d : V → Color) : Prop :=
  Actual E pin c d ∧ projection r c = projection r d

theorem Moves.within (r : Reading) {n : Nat} (h : Moves E pin c d f n) :
    Chain E (Within E pin r) (rename r ∘ d) (rename r ∘ f) := by
  have source {b g : V → Color} {k : Nat} (z : Moves E pin c b g k) : Cell E pin c b := by
    cases z with
    | stay cell => exact cell
    | next cell _ _ => exact cell
  induction h with
  | stay hd => exact .stay (rename_proper r hd.1)
  | next hd go tail ih =>
    refine .next ⟨go.actual_rename r hd.1,?_⟩ ih
    unfold projection
    rw [rename_comp,rename_comp]
    exact hd.2.2.trans (source tail).2.2.symm

theorem Chain.to_actual {r : Reading} (h : Chain E (Within E pin r) c d) :
    Chain E (Actual E pin) c d := by
  induction h with
  | stay hc => exact .stay hc
  | next go _ ih => exact .next go.1 ih

theorem Moves.actual_rename (r : Reading) {n : Nat} (h : Moves E pin c d f n) :
    Chain E (Actual E pin) (rename r ∘ d) (rename r ∘ f) :=
  (h.within r).to_actual

theorem within_iff (support : ∀ i, ¬ pin i → i ∈ l) (r : Reading) :
    Chain E (Within E pin r) c d ↔
      Proper E c ∧ Proper E d ∧ Same pin c d ∧ projection r c = projection r d := by
  constructor
  · intro path
    induction path with
    | stay hc => exact ⟨hc,hc,fun _ _ => rfl,rfl⟩
    | next go _ ih =>
      obtain ⟨hc,_,s,_⟩ := go.1.common
      obtain ⟨_,hd,t,eq⟩ := ih
      exact ⟨hc,hd,fun i h => (t i h).trans (s i h),go.2.trans eq⟩
  · rintro ⟨hc,hd,same,eq⟩
    have start : Cell E pin (rename r ∘ c) (rename r ∘ c) :=
      ⟨rename_proper r hc,fun _ _ => rfl,rfl⟩
    have dest := (rename_cell r).mpr ⟨hd,same,eq.symm⟩
    obtain ⟨n,path⟩ := cell_connected support start dest
    simpa only [rename_comp] using path.within r

/-- 同一投影层内，两份合法着色之间可以用不碰固定点的实际操作相连。 -/
theorem projection_connect (support : ∀ i, ¬ pin i → i ∈ l)
    (hc : Proper E c) (hd : Proper E d) (same : Same pin c d)
    {r : Reading} (eq : projection r c = projection r d) :
    Chain E (Actual E pin) c d :=
  ((within_iff support r).mpr ⟨hc,hd,same,eq⟩).to_actual

theorem Common.connect (support : ∀ i, ¬ pin i → i ∈ l) (h : Common E pin c d) :
    Chain E (Actual E pin) c d := by
  obtain ⟨hc,hd,same,_,eq⟩ := h
  exact projection_connect support hc hd same eq

theorem actual_iff_readings (support : ∀ i, ¬ pin i → i ∈ l) :
    Chain E (Actual E pin) c d ↔ Chain E (Common E pin) c d := by
  constructor
  · intro h
    induction h with
    | stay hc => exact .stay hc
    | next go _ ih => exact .next go.common ih
  · intro h
    induction h with
    | stay hc => exact .stay hc
    | next go _ ih => exact (go.connect support).append ih

end Xinghan.BitFiber
