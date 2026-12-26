import Transport
import Shadow
import Hub

/-!
# 固定实际底图的五步
以真实删点图的完整着色为状态，永远不替换边表。每步在当前着色下重算双色分量。
-/

namespace Xinghan.Fixed

open Xinghan.Reduction
open Xinghan.Shadow (Seat Ink Chart atSeat next raw tau)
open Xinghan.Kempe (Color Link switchAt)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V}
  {o : Seat} {f : Ink → Color} {c : V → Color}

/-- 固定的五个物理位置，起读点可变。 -/
structure Wheel (G : Graph V) (v : V) (x : Seat → V) : Prop where
  planar : Planar G
  rim : Rim G v [x p, x q, x r, x s, x t]
  ring : ∀ i, G.edge (x i) (x (next i))

abbrev Good (G : Graph V) (v : V) (c : V → Color) :=
  Boundary.Proper (cut G v).edge c

def pos (x : Seat → V) (o j : Seat) := x (atSeat o j)
def jump (o : Seat) := atSeat o s

theorem jump_inj : Function.Injective jump := by
  have undo (a : Seat) : atSeat (jump a) r = a := by cases a <;> rfl
  exact fun {a b} h => (undo a).symm.trans ((congrArg (fun i => atSeat i r) h).trans (undo b))

theorem Wheel.view (w : Wheel G v x) (o : Seat) : Wheel G v (pos x o) where
  planar := w.planar
  rim := by
    have h1 := turn_five_rim w.rim
    have h2 := turn_five_rim h1
    have h3 := turn_five_rim h2
    have h4 := turn_five_rim h3
    cases o
    · exact w.rim
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  ring i := by
    unfold pos
    rw [← Shadow.next_at]
    exact w.ring _

theorem Wheel.spoke (w : Wheel G v x) (i : Seat) : G.edge v (x i) :=
  (w.rim.2 _).mp (by cases i <;> simp)

theorem Wheel.edge (w : Wheel G v x) (i : Seat) :
    (cut G v).edge (x i) (x (next i)) := by
  have ne (a) : x a ≠ v := by
    intro h
    have e := w.spoke a
    rw [h] at e
    exact G.irr _ e
  exact ⟨w.ring i, ne _, ne _⟩

theorem has_merge (w : Wheel G v x) (hc : Good G v c) :
    ∃ i, Shadow.Merge (c ∘ x) i := by
  apply Classical.byContradiction
  intro no
  have off (i) : c (x i) ≠ c (x (next (next i))) := fun e => no ⟨i,e⟩
  have near (i) := hc _ _ (w.edge i)
  have hd : Kempe.Distinct c (x p) (x q) (x r) (x s) :=
    ⟨near p,off p,(off s).symm,near q,off q,near r⟩
  rcases hd.covers (c (x t)) with h|h|h|h
  · exact near t h
  · exact off t h
  · exact off r h.symm
  · exact near s h.symm

def readInk (c : V → Color) (y : Seat → V) : Ink → Color
  | A => c (y p)
  | B => c (y q)
  | C => c (y s)
  | D => c (y t)

theorem chart_at (w : Wheel G v x) (bad : ¬ DoubleUse G v)
    (hc : Good G v c) (rep : Shadow.Merge (c ∘ x) o) :
    Chart (c ∘ x) o (readInk c (pos x o)) := by
  have u := w.view o
  have no := fun ok => bad ((double_iff u.rim rfl).mpr ok)
  have eq : c (pos x o p) = c (pos x o r) := rep
  have hd := four_positions no u.rim hc eq
  refine ⟨?_,?_⟩
  · obtain ⟨a,b,d,e,g,i⟩ := hd
    intro j k
    cases j <;> cases k <;> simp [readInk,a,b,d,e,g,i,Ne.symm a,Ne.symm b,Ne.symm d,
      Ne.symm e,Ne.symm g,Ne.symm i] <;> contradiction
  · intro j
    cases j <;> first | rfl | exact eq.symm

theorem chart_ink (h : Chart (c ∘ x) o f) : readInk c (pos x o) = f := by
  funext i
  cases i
  · exact h.read p
  · exact h.read q
  · exact h.read s
  · exact h.read t

theorem chart_unique {a : Seat} {g : Ink → Color} (h : Chart (c ∘ x) o f)
    (k : Chart (c ∘ x) a g) : o = a ∧ f = g := by
  have eq := (k.unique o).mp ((h.unique o).mpr rfl)
  subst a
  exact ⟨rfl,(chart_ink h).symm.trans (chart_ink k)⟩

/-- 换位的支撑逐步从当前 c 重算，不是从五个位置猜测。 -/
abbrev Block (G : Graph V) (v : V) (x : Seat → V) (o : Seat) (f : Ink → Color)
    (c : V → Color) : V → Prop :=
  Link (cut G v).edge c (f A) (f C) (pos x o p)

noncomputable def move (G : Graph V) (v : V) (x : Seat → V) (o : Seat)
    (f : Ink → Color) (c : V → Color) : V → Color :=
  switchAt (cut G v).edge c (f A) (f C) (pos x o p)

theorem move_twice (G : Graph V) (v : V) (x : Seat → V) (o : Seat)
    (f : Ink → Color) (c : V → Color) : move G v x o f (move G v x o f c) = c :=
  Kempe.switchAt_twice _ _ _ _ _

theorem move_good (hc : Good G v c) (x : Seat → V) (o : Seat) (f : Ink → Color) :
    Good G v (move G v x o f c) := by
  have ok : Kempe.Proper (cut G v).edge c := fun {_ _} e => hc _ _ e
  exact fun _ _ e => Kempe.switchAt_proper ok _ _ _ e

/-- 分量若沿圈碰到 s，则另一对可解开，中心有位。 -/
theorem collision_wins (w : Wheel G v x) (hc : Good G v c)
    (h : Chart (c ∘ x) o f) (touch : Block G v x o f c (pos x o s)) :
    DoubleUse G v := by
  let y := pos x o
  have u := w.view o
  have seen (j : Seat) : c (y j) = f (raw j) := h.read j
  have rep : c (y p) = c (y r) := (seen p).trans (seen r).symm
  apply (double_iff u.rim rfl).mpr
  apply Classical.byContradiction
  intro no
  have jam := (colorable_or_hub w.planar u.rim (u.ring p) (u.ring q) (u.ring r)
    (u.ring s) (u.ring t) hc rep).resolve_left no
  have nd : [y p, y q, y r, y s, y t].Nodup := u.rim.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨_,pr,ps,_⟩,⟨_,qs,qt⟩,⟨_,rt⟩,_⟩ := nd
  have nc := five_noncrossing_both w.planar (u.spoke p) (u.spoke q) (u.spoke r)
    (u.spoke s) (u.spoke t) (u.ring p) (u.ring q) (u.ring r) (u.ring s) (u.ring t)
    pr ps qs qt rt
  have stop := (Kempe.five_side_breaks jam.1 rep.symm nc.1 nc.2 jam.2.1 jam.2.2.1).1
  apply stop
  change Link _ c (c (y p)) (c (y s)) (y p) (y s)
  rw [seen p,seen s]
  exact touch

theorem boundary_block (w : Wheel G v x) (h : Chart (c ∘ x) o f)
    (sep : ¬ Block G v x o f c (pos x o s)) (j : Seat) :
    Block G v x o f c (pos x o j) ↔ j = p := by
  have seen (i : Seat) : c (pos x o i) = f (raw i) := h.read i
  have inside (i) (hi : Block G v x o f c (pos x o i)) : raw i = A ∨ raw i = C := by
    have u := hi.ends
    unfold Kempe.Two at u
    rw [seen i] at u
    exact u.imp (fun e => h.separate e) (fun e => h.separate e)
  constructor
  · intro hi
    cases j
    · rfl
    · rcases inside q hi with t | t <;> cases t
    · exact False.elim (sep (hi.step (.inl ((w.view o).edge r)) (.inr (seen s))))
    · exact False.elim (sep hi)
    · rcases inside t hi with a | a <;> cases a
  · rintro rfl
    exact Kempe.Walk.start (.inl (seen p))

theorem move_chart (w : Wheel G v x) (h : Chart (c ∘ x) o f)
    (sep : ¬ Block G v x o f c (pos x o s)) :
    Chart ((move G v x o f c) ∘ x) (jump o) (f ∘ tau) := by
  have eq : (move G v x o f c) ∘ x = Shadow.action o f (.ac false) := by
    funext a
    generalize hx : atSeat (Shadow.back o) a = i
    have hi : atSeat o i = a := hx ▸ Shadow.redo o a
    rw [← hi,h.action_at]
    change Kempe.paint c (f A) (f C) (Block G v x o f c) (pos x o i) = _
    by_cases he : i = p
    · rw [he]
      rw [Kempe.paint_in ((boundary_block w h sep p).mpr rfl)]
      change Kempe.flip _ _ (c (pos x o p)) = f C
      have hp : c (pos x o p) = f A := h.read p
      rw [hp,Kempe.flip_left]
    · rw [Kempe.paint_out (fun hi => he ((boundary_block w h sep i).mp hi))]
      simp [Shadow.members,he]
      rfl
  rw [eq]
  exact h.closed (.ac false)

end Xinghan.Fixed
