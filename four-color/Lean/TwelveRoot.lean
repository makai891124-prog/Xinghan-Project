import TwelveCyclic

/-! 相反初值下，同一条交界边的两个端点在半程换根。 -/
namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.Ten (stamp Time Clock Avoid)
variable {u z w y g h : V}

open Xinghan.ReturnOrder (Frozen)
variable {ρ : Bits G v x l c}


open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link Two)

theorem Setup.phase_switch (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (e : P.innerStep fs σ i y z) (l0 : P.coilLevel σ y = 0) (l1 : P.coilLevel σ z = 1) :
    P.innerStep fs τ i y z ∧ P.coilLevel τ y = 5 ∧ P.coilLevel τ z = 6 ∧
    ∀ u, u = y ∨ u = z →
      Link (cut G v).edge (P.half σ) (f A) (f C) (x s) u ∧
      Link (cut G v).edge (P.half τ) (f A) (f C) (x p) u := by
  have key : gatePhase (P.coilLevel σ y) (P.coilLevel σ z) := .inl (.inl ⟨l0,l1⟩)
  obtain ⟨e',key',_⟩ := P.phase_transfer hs ht surface go go' same same' e key
  obtain ⟨a,_,_,ay,yz,za⟩ := P.inner_triangle surface e
  obtain ⟨my,mz⟩ := P.finite.2 _ _ yz
  obtain ⟨_,_,ry,rz⟩ := (P.phase_face hs go e.1 e.2.1 ay yz za).1 key
  obtain ⟨_,_,ty,tz⟩ := (P.phase_face ht go' e.1 e.2.1 ay yz za).1 key'
  have ly : P.coilLevel τ y = 0 ∨ P.coilLevel τ y = 5 :=
    ty.1.mp ((P.same_dim hs ht my).mp (ry.1.mpr (.inl l0)))
  have l5 : P.coilLevel τ y = 5 := by
    have first {ξ : Bits G v x l c} (h : P.coilLevel ξ y = 0) : P.history ξ y 0 = B := by
      unfold Setup.coilLevel innerLevel oddLevel at h
      split at h
      · assumption
      split at h <;> split at h <;> try omega
    exact ly.resolve_left fun h => diff ((P.bit_eq (P.owner_tag e.1).2).mp
      ((P.history_ink hs 0 (by decide) y).symm.trans ((congrArg f
        ((first l0).trans (first h).symm)).trans (P.history_ink ht 0 (by decide) y))))
  have l6 : P.coilLevel τ z = 6 := by unfold gatePhase crossPhase at key'; omega
  refine ⟨e',l5,l6,?_⟩
  have roots {u w : V} (m : u ∈ l) (r : phaseRead (P.history σ u) (P.history σ w))
      (t : phaseRead (P.history τ u) (P.history τ w))
      (lo : P.coilLevel σ u ≤ 1) (hi : P.coilLevel τ u = 5 ∨ P.coilLevel τ u = 6) :
      Link (cut G v).edge (P.half σ) (f A) (f C) (x s) u ∧
      Link (cut G v).edge (P.half τ) (f A) (f C) (x p) u := by
    refine ⟨P.middle_other hs m ?_ ?_,(P.mid_pulse ht u).mp (t.2.1.mpr hi)⟩
    · unfold Two
      rw [← P.five_color_at hs m]
      exact r.2.2.1.imp (congrArg f) (congrArg f)
    · rw [← P.mid_pulse hs,r.2.1]
      unfold Setup.coilLevel at lo
      omega
  rintro u (rfl|rfl)
  · exact roots my ry ty (by omega) (.inl l5)
  · exact roots mz rz tz (by omega) (.inr l6)


theorem Setup.reverse_switch (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (e : P.innerStep fs σ i y z) (l5 : P.coilLevel σ y = 5) (l6 : P.coilLevel σ z = 6) :
    P.innerStep fs τ i y z ∧ P.coilLevel τ y = 0 ∧ P.coilLevel τ z = 1 ∧
    ∀ u, u = y ∨ u = z →
      Link (cut G v).edge (P.half τ) (f A) (f C) (x s) u ∧
      Link (cut G v).edge (P.half σ) (f A) (f C) (x p) u := by
  have key : gatePhase (P.coilLevel σ y) (P.coilLevel σ z) := .inr (.inr ⟨l6,l5⟩)
  obtain ⟨e',key',_⟩ := P.phase_transfer hs ht surface go go' same same' e key
  obtain ⟨a,_,_,ay,yz,za⟩ := P.inner_triangle surface e
  have m := (P.finite.2 _ _ yz).1
  obtain ⟨_,_,ry,_⟩ := (P.phase_face hs go e.1 e.2.1 ay yz za).1 key
  obtain ⟨_,_,ty,_⟩ := (P.phase_face ht go' e.1 e.2.1 ay yz za).1 key'
  have ly : P.coilLevel τ y = 0 ∨ P.coilLevel τ y = 5 :=
    ty.1.mp ((P.same_dim hs ht m).mp (ry.1.mpr (.inr l5)))
  have first {ξ : Bits G v x l c} (h : P.coilLevel ξ y = 5) (live : P.live ξ)
      (move : P.out ξ i ≠ ξ i) : P.history ξ y 0 = C := by
    rcases P.seam_ends live e.1 move m with ⟨b,_⟩|⟨k,_⟩
    · unfold Setup.coilLevel innerLevel evenLevel at h
      rw [ite_eq_left b] at h
      grind only
    · exact k
  have l0 := ly.resolve_right fun h => diff ((P.bit_eq (P.owner_tag e.1).2).mp
    ((P.history_ink hs 0 (by decide) y).symm.trans ((congrArg f
      ((first l5 hs go).trans (first h ht go').symm)).trans (P.history_ink ht 0 (by decide) y))))
  have l1 : P.coilLevel τ z = 1 := by unfold gatePhase crossPhase at key'; omega
  exact ⟨e',l0,l1,(P.phase_switch ht hs surface go' go same' same (Ne.symm diff)
    e' l0 l1).2.2.2⟩

end Xinghan.Joint
