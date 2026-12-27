import ThirteenPulseSum

/-! 重复面先保留取向。每一张面上的环量都有四项精确分解。 -/

namespace Xinghan.Joint

open Classical
variable {x y z : ViewPair} {m n : Frame}

open Pulse

theorem ViewPair.pulse_unit (h : x.patch y z) (k : z.contact) :
    unitOf (x.localMark y) =
      unitOf (x.atAC ∧ y.atDA) + unitOf (x.atAA ∧ y.atDB) +
      unitOf (x.atAC ∧ y.atCB) + unitOf (x.atCC ∧ y.atDB) := by
  have r : ¬(x.atAC ∧ (y.atDA ∨ y.atCB) ∧ (x.atAA ∨ x.atCC) ∧ y.atDB) := by
    have p := h.1
    simp only [atAC,atAA,atCC,outside,Frame.good,Frame.ad,Frame.bc,Frame.la,Frame.lc,
      Frame.rootA] at p ⊢
    grind only
  have a : ¬((x.atAC ∧ y.atDA) ∧ (x.atAC ∧ y.atCB)) := by
    have p := h.2.1
    simp only [atDA,atCB,outside,Frame.good,Frame.ad,Frame.bc,Frame.ld,Frame.lc] at p ⊢
    grind only
  have b : ¬((x.atAA ∧ y.atDB) ∧ (x.atCC ∧ y.atDB)) := by
    have p := h.1
    simp only [atAA,atCC,outside,Frame.good,Frame.ad,Frame.bc,Frame.la,Frame.lc] at p ⊢
    grind only
  rw [at_stop h k,unit_or (by simpa only [and_assoc] using r),and_or_left,or_and_right,
    unit_or a,unit_or b]
  omega

theorem ViewPair.pulse_curl (h : x.patch y z) (k : z.contact) :
    x.curl y z =
      between atAC atDA x y + between atAA atDB x y +
      between atAC atCB x y + between atCC atDB x y := by
  have g : x.mid.link z.mid := Frame.turn_link h.2.2.2.2.1.2.2.1
  have l : y.mid.link z.mid := h.2.2.2.2.1.2.1
  rw [curl,(contact_delta h.2.1 h.2.2.1 l k).1,(contact_delta h.1 h.2.2.1 g k).2,
    delta_mark x y h.1 h.2.1,pulse_unit h k,pulse_unit (patch_turn h) k]
  unfold between
  omega

end Xinghan.Joint
