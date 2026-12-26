import FiberGlue
import SignedUnion
import BitMove

/-! 从带符号的容斥返回到同一张图的一次实际交换。 -/

namespace Xinghan.BitFiber

open Xinghan.Boundary (Color Proper)
open Xinghan.Kempe (Walk Two)
open Classical

variable {V : Type} {E : V → V → Prop} {pin : V → Prop}
  {c d : V → Color} {u v : V}

open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat)
open Xinghan.Shadow.Seat
variable {l : List V} {x : Seat → V} {b : V → Color} {rs : List (V → Color)}
  {G : Graph V}

open Xinghan.SignCube (response)

noncomputable def probes (E : V → V → Prop) (pin : V → Prop) (c : V → Color)
    (l : List V) (x : Seat → V) (b : V → Color) := compile E pin c (tests E l x b)

theorem avoids_jam (hs : EdgeTable E l) (σ : Key E pin c → Bool) :
    Clauses.Avoids (probes E pin c l x b) σ ↔ ¬ Jam E x b (realize E pin c σ) := by
  rw [probes,Clauses.avoids_iff,hits_iff,jam_iff hs]

theorem response_wins (w : Fixed.Wheel G v x) (rim : ∀ j, pin (x j)) (eq : b (x p) = b (x r))
    (hs : EdgeTable (cut G v).edge l) (hc : Fixed.Good G v c) (sc : Same pin b c)
    {L : List (Key (cut G v).edge pin c)} (nd : L.Nodup) (all : ∀ i, i ∈ L)
    {t : Key (cut G v).edge pin c → Bool}
    (nz : response L t (probes (cut G v).edge pin c l x b) ≠ 0) :
    DoubleUse G v :=
  exit_wins w rim eq hs hc sc (SignCube.response_exit nd all nz)

/-- 从指定起点出发，无须越出当前第一位分组就能到达这种出口的充要条件。 -/
theorem reachable_iff (hs : EdgeTable E l) (support : ∀ i, ¬ pin i → i ∈ l)
    (hc : Proper E c) :
    (∃ d n, Moves E pin c c d n ∧ ¬ Jam E x b d) ↔
      Clauses.reduce (ids support E c) (probes E pin c l x b) = [] := by
  rw [← Clauses.exit_iff_empty (ids_all support E c),probes,exit_cell hc]
  constructor
  · rintro ⟨d,n,h,free⟩
    refine ⟨d,?_,mt (jam_iff hs x b).mp free⟩
    have last {a f : V → Color} {k : Nat} (go : Moves E pin c a f k) : Cell E pin c f := by
      induction go with
      | stay m => exact m
      | next _ _ _ ih => exact ih
    exact last h
  · rintro ⟨d,hd,free⟩
    obtain ⟨n,path⟩ := cell_connected support (show Cell E pin c c from ⟨hc,fun _ _ => rfl,rfl⟩) hd
    exact ⟨d,n,path,mt (jam_iff hs x b).mpr free⟩

theorem pivotal_move (hs : EdgeTable E l) (hc : Proper E c)
    {i : Key E pin c} {L : List (Key E pin c)}
    (nd : (i :: L).Nodup) (all : ∀ j, j ∈ i :: L)
    {t : Key E pin c → Bool} (used : t i = true)
    (nz : response (i :: L) t (probes E pin c l x b) ≠ 0) :
    ∃ d f, Cell E pin c d ∧ Cell E pin c f ∧ Step E pin d f ∧
      (∀ u, d u ≠ f u ↔ i.val u) ∧ (Jam E x b d ↔ ¬ Jam E x b f) := by
  rw [SignCube.response_eq nd all] at nz
  obtain ⟨σ,off,changeTest⟩ := SignCube.pivotal (List.nodup_cons.mp nd).1 used nz
  obtain ⟨u,un,link,free,move⟩ := raise_switch i σ off
  refine ⟨_,_,valid hc σ,valid hc (Fixed.raiseBit i σ),
    ⟨u,un,fun v h => free v ((link v).mp h),move⟩,?_,?_⟩
  · intro j
    constructor
    · intro ne
      apply byContradiction
      intro outside
      apply ne
      rw [move,Kempe.switchAt,Kempe.paint_out (mt (link j).mp outside)]
    · intro inside eq
      have same := congrArg Prod.snd eq
      simp [realize,tag_of_mem i inside,read,change,off,Fixed.raiseBit] at same
  · rw [avoids_jam hs,avoids_jam hs,not_not] at changeTest
    exact ⟨fun h k => (changeTest.mpr k) h, fun h => byContradiction fun no => h (changeTest.mp no)⟩

end Xinghan.BitFiber
