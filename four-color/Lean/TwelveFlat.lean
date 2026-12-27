import TwelveIntegral

/-! 两份相反方向的十时刻记录若在一点退化，退化将沿整个 BC 分量传播。 -/
namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut reverse_walk)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Shadow.Seat
open Xinghan.Kempe (Color Walk Two Link)
open Xinghan.BitFiber
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e u z w y g h : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.Ten (stamp Time recent)

def flatTimes (r t : Time → Ink) : Prop :=
  (r 0 = B ∧ ¬stamp r 2 ∧ ¬stamp r 3 ∧ ¬stamp r 4 ∧ ¬stamp r 5 ∧ stamp t 2 ∧ stamp t 5) ∨
  (t 0 = B ∧ ¬stamp t 2 ∧ ¬stamp t 3 ∧ ¬stamp t 4 ∧ ¬stamp t 5 ∧ stamp r 2 ∧ stamp r 5)

theorem flat_step_clock {r s : Time → Ink} (ro : OpenTime r) (so : OpenTime s)
    (ne : ∀ k, r k ≠ s k) (r₀ : r 0 = B) (r₈ : stamp r 8) (s₀ : s 0 = C) (s₉ : stamp s 9)
    (r₂ : ¬ stamp r 2) (r₃ : ¬ stamp r 3) (r₄ : ¬ stamp r 4) (r₅ : ¬ stamp r 5) :
    stamp s 2 ∧ stamp s 5 := by
  have r0 : ¬ stamp r 0 := fun h => nomatch r₀.symm.trans h
  have s0 : ¬ stamp s 0 := fun h => nomatch s₀.symm.trans h
  have r1 : ¬ stamp r 1 := fun h => nomatch ((ro 0 (by decide)).2.mpr r₀).symm.trans h
  have r6 : ¬ stamp r 6 := fun h => (ro.gap 6 (by decide) h).2 r₈
  have r7 : ¬ stamp r 7 := fun h => (ro.gap 7 (by decide) h).1 r₈
  have u := open_cover ro so ne 0 (by decide)
  have v := open_cover ro so ne 2 (by decide)
  have w := open_cover ro so ne 3 (by decide)
  have x := open_cover ro so ne 5 (by decide)
  have a := so.gap 1 (by decide)
  have b := so.gap 2 (by decide)
  have c := so.gap 4 (by decide)
  simp only [recent,show (0 : Time) + 1 = 1 from rfl,show (0 : Time) + 2 = 2 from rfl,
    show (1 : Time) + 1 = 2 from rfl,show (1 : Time) + 2 = 3 from rfl,
    show (2 : Time) + 1 = 3 from rfl,show (2 : Time) + 2 = 4 from rfl,
    show (3 : Time) + 1 = 4 from rfl,show (3 : Time) + 2 = 5 from rfl,
    show (4 : Time) + 1 = 5 from rfl,show (4 : Time) + 2 = 6 from rfl,
    show (5 : Time) + 1 = 6 from rfl,show (5 : Time) + 2 = 7 from rfl] at *
  have q : stamp s 9 → ¬ stamp s 7 := fun h m => (so.gap 7 (by decide) m).2 h
  grind only

theorem Setup.flat_forward (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (my : P.owner y = some i) (mz : P.owner z = some i) (edge : (cut G v).edge y z)
    (r : P.history σ y 0 = B ∧ ¬stamp (P.history σ y) 2 ∧ ¬stamp (P.history σ y) 3 ∧
      ¬stamp (P.history σ y) 4 ∧ ¬stamp (P.history σ y) 5 ∧ stamp (P.history τ y) 2 ∧
      stamp (P.history τ y) 5) :
    flatTimes (P.history σ z) (P.history τ z) := by
  obtain ⟨y0,y2,y3,y4,y5,t2,t5⟩ := r
  obtain ⟨mu,mw⟩ := P.finite.2 _ _ edge
  have y8 := ((P.seam_ends hs my go mu).resolve_right
    (fun h => nomatch y0.symm.trans h.1)).2
  obtain ⟨z0,z9⟩ := (P.seam_ends hs mz go mw).resolve_left
    (fun h => P.hist_ne hs edge 0 (y0.trans h.1.symm))
  have tz0 := ((P.seam_ends ht mz go' mw).resolve_right (fun h => by
    apply diff
    apply (P.bit_eq (P.owner_tag mz).2).mp
    exact (P.history_ink hs 0 (by decide) z).symm.trans
      ((congrArg f (z0.trans h.1.symm)).trans (P.history_ink ht 0 (by decide) z)))).1
  obtain ⟨z2,z5⟩ := flat_step_clock (P.open_time hs mu) (P.open_time hs mw)
    (P.time_ne hs edge) y0 y8 z0 z9 y2 y3 y4 y5
  have blank := mt (P.same_dim hs ht mw).mpr (not_or.mpr ((P.open_time hs mw).gap 2 (by decide) z2))
  have k := not_or.mp blank
  exact .inr ⟨tz0, fun h => P.hist_ne ht edge 2 (t2.trans h.symm),k.1,k.2,
    fun h => P.hist_ne ht edge 5 (t5.trans h.symm),z2,z5⟩

theorem Setup.flat_spread (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (my : P.owner y = some i) (mz : P.owner z = some i)
    (flat : flatTimes (P.history σ y) (P.history τ y)) :
    flatTimes (P.history σ z) (P.history τ z) := by
  have v₁ := (tag_mem_iff i y).mp (P.owner_tag my).2
  have v₂ := (tag_mem_iff i z).mp (P.owner_tag mz).2
  obtain ⟨o,_,h⟩ := i.property
  rw [h] at v₁ v₂
  have way := (reverse_walk v₁).append v₂
  clear v₂ mz
  induction way with
  | start => exact flat
  | @step a b path e _ ih =>
    have ab : (cut G v).edge a b := e.elim (fun k => k.1) (fun k => (cut G v).symm k.1)
    have owner {u} (p : Reach (cut G v).edge c y u) : P.owner u = some i := by
      unfold Setup.owner
      rw [← mask_along p,← tag_eq (Fixed.lanePin x l) p]
      exact my
    have ma := owner path
    have mb := owner (path.step e trivial)
    rcases ih with f|f
    · exact P.flat_forward hs ht go go' diff ma mb ab f
    · exact (P.flat_forward ht hs go' go (Ne.symm diff) ma mb ab f).symm

theorem Setup.pair_not_flat (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (nz : P.innerSum fs σ i true ≠ 0) (m : P.owner y = some i) :
    ¬ flatTimes (P.history σ y) (P.history τ y) := by
  intro flat
  obtain ⟨z,mz,l2,_⟩ := P.inner_five hs surface go nz 2 (.inl rfl)
  have zflat := P.flat_spread hs ht go go' diff m mz flat
  unfold Setup.coilLevel innerLevel evenLevel oddLevel at l2
  unfold flatTimes at zflat
  grind only

end Xinghan.Joint
