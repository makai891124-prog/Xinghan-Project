import TwelvePhase

/-! 固定非 BC 初值，在两份本位十步翻向的实现之间搬运同一条内边。 -/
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

theorem Setup.quiet_four (P : Setup G v x l f c) (hs : P.live σ) (m : u ∈ l) :
    quietAt (stamp (P.history σ u)) ↔ ¬ runHit G v x f (P.start σ) 4 u := by
  have p : pulseAt (P.history σ u) 4 ↔ winPulse (stamp (P.history σ u) 2)
      (stamp (P.history σ u) 3) (stamp (P.history σ u) 4) (stamp (P.history σ u) 5) :=
    window_pulse (P.open_time hs m) 2 (by decide)
  unfold quietAt
  rw [← p]
  apply not_congr
  have step := P.step_four hs m
  constructor
  · intro pulse
    apply byContradiction
    intro no
    have e : P.history σ u 5 = Shadow.rev (P.history σ u 4) := by simpa [Roles.Step,no] using step
    change (P.history σ u 4 = A ∧ P.history σ u 5 = A) ∨
      (P.history σ u 4 = C ∧ P.history σ u 5 = D) at pulse
    rcases pulse with ⟨h,k⟩|⟨h,k⟩ <;> simp [h,k,Shadow.rev] at e
  · exact Roles.touched step

theorem Setup.same_dim (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ) (m : u ∈ l) :
    dimAt (stamp (P.history σ u)) ↔ dimAt (stamp (P.history τ u)) := by
  unfold dimAt
  rw [← P.fifth_bc hs m,← P.fifth_bc ht m,P.half_mask hs ht]

theorem Setup.trace_same (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (mu : u ∈ l) (my : y ∈ l) (mz : z ∈ l) :
    fixedTrace (stamp (P.history σ u)) (stamp (P.history σ y)) (stamp (P.history σ z)) ↔
    fixedTrace (stamp (P.history τ u)) (stamp (P.history τ y)) (stamp (P.history τ z)) := by
  unfold fixedTrace
  rw [P.same_dim hs ht my,P.same_dim hs ht mz,
    P.quiet_four hs mu,P.quiet_four hs my,P.quiet_four hs mz,
    P.quiet_four ht mu,P.quiet_four ht my,P.quiet_four ht mz,
    P.half_hit hs ht mu,P.half_hit hs ht my,P.half_hit hs ht mz]

theorem Setup.phase_face (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (my : P.owner y = some i) (mz : P.owner z = some i)
    (uy : (cut G v).edge u y) (yz : (cut G v).edge y z) (zu : (cut G v).edge z u) :
    let r := P.history σ
    let t := gatePhase (P.coilLevel σ y) (P.coilLevel σ z)
    let w := fixedTrace (stamp (r u)) (stamp (r y)) (stamp (r z))
    (t → w ∧ (stamp (r u) 7 ↔ dimAt (stamp (r u))) ∧
      phaseRead (r y) (r z) ∧ phaseRead (r z) (r y)) ∧
    (w → ¬ (stamp (r u) 0 ↔ dimAt (stamp (r u))) → t) := by
  obtain ⟨a,b⟩ := P.finite.2 _ _ uy
  have d := (P.finite.2 _ _ zu).1
  have ou := P.open_time hs a
  have oy := P.open_time hs b
  have oz := P.open_time hs d
  have h := P.time_ne hs uy
  have k := P.time_ne hs ((cut G v).symm zu)
  have n := P.time_ne hs yz
  dsimp only [Setup.coilLevel]
  rcases P.seam_ends hs my go b with ⟨s,w⟩|⟨s,w⟩
  · have m := (P.seam_ends hs mz go d).resolve_left (fun h => n 0 (s.trans h.1.symm))
    exact phase_clock ou oy oz h k n s w m.1 m.2
  · have m := (P.seam_ends hs mz go d).resolve_right (fun h => n 0 (s.trans h.1.symm))
    have := phase_clock ou oz oy k h (fun t => Ne.symm (n t)) m.1 m.2 s w
    unfold fixedTrace gatePhase at *
    grind only


theorem Setup.phase_transfer (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (e : P.innerStep fs σ i y z) (key : gatePhase (P.coilLevel σ y) (P.coilLevel σ z)) :
    P.innerStep fs τ i y z ∧ gatePhase (P.coilLevel τ y) (P.coilLevel τ z) ∧
      ∀ u, (cut G v).edge u y → (cut G v).edge z u →
        (P.alignedAt σ u ↔ P.alignedAt τ u) := by
  obtain ⟨a,b,sa,sb,ay,za,by',zb,fa,fb,_⟩ := P.reset_coil hs surface e
  obtain ⟨_,_,_,_,yz,_⟩ := P.inner_triangle surface e
  have outside {u} (uy : (cut G v).edge u y) (zu : (cut G v).edge z u) :
      mask c u ≠ (f B).1 := fun h => P.not_three_owners uy yz zu
    (P.owners_along e.1 ((cut G v).symm uy) h) e.1 e.2.1
  have dup {u} (uy : (cut G v).edge u y) (zu : (cut G v).edge z u) :
      (stamp (P.history σ u) 0 ↔ stamp (P.history τ u) 0) ∧
      (stamp (P.history σ u) 7 ↔ dimAt (stamp (P.history τ u))) := by
    have m := (P.phase_face hs go e.1 e.2.1 uy yz zu).1 key
    rw [P.initial_d hs,P.initial_d ht,P.frozen_ad same same' (outside uy zu)]
    exact ⟨Iff.rfl,m.2.1.trans (P.same_dim hs ht (P.finite.2 _ _ uy).1)⟩
  have new : gatePhase (P.coilLevel τ y) (P.coilLevel τ z) := by
    have src := (P.phase_face hs go e.1 e.2.1 by' yz zb).1 key
    have eq := dup by' zb
    obtain ⟨mb,my⟩ := P.finite.2 _ _ by'
    apply (P.phase_face ht go' e.1 e.2.1 by' yz zb).2
      ((P.trace_same hs ht mb my (P.finite.2 _ _ zb).1).mp src.1)
    exact fun h => sb (eq.1.trans (h.trans eq.2.symm))
  have agree (u) (uy : (cut G v).edge u y) (zu : (cut G v).edge z u) :
      P.alignedAt σ u ↔ P.alignedAt τ u := by
    have eq := dup uy zu
    have rd := (P.phase_face ht go' e.1 e.2.1 uy yz zu).1 new
    unfold Setup.alignedAt
    rw [eq.1,eq.2,rd.2.1]
  have out {u} (uy : (cut G v).edge u y) (zu : (cut G v).edge z u) :
      P.owner u ≠ some i := fun h => outside uy zu (P.owner_tag h).1
  exact ⟨⟨e.1,e.2.1,⟨a,(agree a ay za).mp sa,out ay za,fa⟩,
    b,mt (agree b by' zb).mpr sb,out by' zb,fb⟩,new,agree⟩

end Xinghan.Joint
