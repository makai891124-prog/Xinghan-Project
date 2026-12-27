import ThirteenSample

/-!
# 任取两张图样，必有一端的一种颜色在一个方向上全部缺席

既不假定两张相邻，也不需要一一配对。只要五步之间确有一次来回，
缺席位置不能是边界上或支撑以外的钉住位置。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin)
open Xinghan.Flux (Surface)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {fs : List (Ten.Face V)}
variable {u z w g h : V} {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'}
variable {S : List (V → Color)}

def Panel.gap (P : Panel G v x l f c) (Q : Panel G v x l f c') (u : V) :=
  (∃ σ, ∀ η, P.start η u = P.start σ u → mask (P.half η) ≠ mask c') ∨
  (∃ τ, ∀ η, mask (P.half η) = mask c' → P.half η u ≠ Q.start τ u)

theorem Panel.find_gap (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (same : Same (lanePin x l) c c') (fail : ¬ P.projects Q) :
    ∃ u, P.gap Q u := by
  apply byContradiction
  intro none
  apply fail
  refine ⟨same,?_,?_⟩
  · intro u σ
    apply byContradiction
    intro no
    exact none ⟨u,.inl ⟨σ,fun η e k => no ⟨⟨η,k⟩,e⟩⟩⟩
  intro u τ
  apply byContradiction
  intro no
  exact none ⟨u,.inr ⟨τ,fun η k e => no ⟨⟨η,k⟩,e⟩⟩⟩

theorem Panel.pair_gap (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (same : Same (lanePin x l) c c') (rim : RimLaw (cut G v).edge x) (bad : ¬ DoubleUse G v) :
    ∃ u, P.gap Q u ∨ Q.gap P u := by
  by_cases t : P.projects Q
  · have g : ¬Q.projects P := fun k => bad (P.pair_double Q ⟨t,k⟩ rim)
    obtain ⟨u,z⟩ := Q.find_gap P (fun _ m => (same _ m).symm) g
    exact ⟨u,.inr z⟩
  obtain ⟨u,z⟩ := P.find_gap Q same t
  exact ⟨u,.inl z⟩

theorem Panel.gap.internal (h : P.gap Q u) (bad : ¬ DoubleUse G v)
    (same : Same (lanePin x l) c c') (ξ : P.active Q) :
    ¬ lanePin x l u := by
  intro pin
  have left (τ) : P.start τ u = c u :=
    (P.space_spec.mp (P.start_mem τ)).1.2 _ pin
  rcases h with ⟨σ,k⟩|⟨σ,k⟩
  · exact k ξ.val ((left _).trans (left _).symm) ξ.property
  have right : Q.start σ u = c u := (P.close_space Q same (Q.start_mem σ)).1.2 _ pin
  exact k ξ.val ξ.property (((P.half_valid (P.all_live_of_bad bad _)).2 _ pin).trans right.symm)

theorem Panel.gap.mass (h : P.gap Q w) (bad : ¬ DoubleUse G v)
    (same : Same (lanePin x l) c c') (full : Full (cut G v).edge (lanePin x l) c S)
    (ep : (cut G v).edge (x p) u) (eq : (cut G v).edge (x q) u)
    (opp : mask c u ≠ mask c' u) :
    P.space.length + 2*Q.space.length ≤ S.length ∨
    2*P.space.length + Q.space.length ≤ S.length := by
  have a := P.from_space P (fun _ _ => rfl) u
  have b := P.from_space Q same u
  rcases h with ⟨σ,k⟩|⟨τ,k⟩
  · left
    obtain ⟨M,nd,sub,size,col⟩ := P.large_slice σ w
    have z := (a.part nd sub).next bad ep eq
    rw [← Bool.eq_not_of_ne opp.symm] at z
    have apart : ∀ d ∈ M.map P.send, d ∈ Q.space → False := by
      intro d m n
      obtain ⟨e,t,rfl⟩ := List.mem_map.mp m
      obtain ⟨η,rfl⟩ := P.space_code (sub t)
      exact k η (col _ t) (Q.space_spec.mp n).2
    have r := (z.join b apart).bound bad ep eq full
    rw [List.length_append,List.length_map] at r
    omega
  right
  obtain ⟨M,nd,sub,size,col⟩ := Q.large_slice τ w
  have z := a.next bad ep eq
  rw [← Bool.eq_not_of_ne opp.symm] at z
  have apart : ∀ d ∈ P.space.map P.send, d ∈ M → False := by
    intro d m n
    obtain ⟨e,t,rfl⟩ := List.mem_map.mp m
    obtain ⟨η,rfl⟩ := P.space_code t
    exact k η (Q.space_spec.mp (sub n)).2 (col _ n)
  have r := (z.join (b.part nd sub) apart).bound bad ep eq full
  rw [List.length_append,List.length_map] at r
  omega

/-! 任取两张不同图样，合计至多占全体实现的四分之三。 -/

theorem Panel.pair_mass (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (same : Same (lanePin x l) c c') (diff : mask c ≠ mask c')
    (full : Full (cut G v).edge (lanePin x l) c S)
    (rim : RimLaw (cut G v).edge x) (bad : ¬ DoubleUse G v) :
    2*P.space.length ≤ S.length ∧ 2*Q.space.length ≤ S.length ∧
    P.space.length + Q.space.length + min P.space.length Q.space.length ≤ S.length := by
  obtain ⟨u,ep,eq⟩ := rim.pq P.wheel
  have a := P.from_space P (fun _ _ => rfl) u
  have b := P.from_space Q same u
  refine ⟨a.bound bad ep eq full,b.bound bad ep eq full,?_⟩
  by_cases equal : mask c u = mask c' u
  · rw [← equal] at b
    have z := (a.join b (fun d m n => diff
      ((P.space_spec.mp m).2.symm.trans (Q.space_spec.mp n).2))).bound bad ep eq full
    rw [List.length_append] at z
    omega
  obtain ⟨w,h|h⟩ := P.pair_gap Q same rim bad
  · have := h.mass bad same full ep eq equal
    omega
  have := h.mass bad (fun _ m => (same _ m).symm) (P.full_rebase Q same full) ep eq
    (Ne.symm equal)
  omega

theorem Panel.quarter_out (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (same : Same (lanePin x l) c c') (diff : mask c ≠ mask c')
    (full : Full (cut G v).edge (lanePin x l) c S)
    (rim : RimLaw (cut G v).edge x) (bad : ¬ DoubleUse G v) :
    4*(P.space.length + Q.space.length) ≤ 3*S.length ∧
    (4*(P.space.length + Q.space.length) = 3*S.length →
      (2*P.space.length = S.length ∧ 4*Q.space.length = S.length ∨
       2*Q.space.length = S.length ∧ 4*P.space.length = S.length)) ∧
    (P.space.length = Q.space.length → 3*P.space.length ≤ S.length) := by
  have := P.pair_mass Q same diff full rim bad
  omega

theorem Panel.pair_density_exit (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (same : Same (lanePin x l) c c') (diff : mask c ≠ mask c')
    (full : Full (cut G v).edge (lanePin x l) c S)
    (surface : Surface (cut G v).edge x fs)
    (lt : S.length < P.space.length + Q.space.length + min P.space.length Q.space.length) :
    DoubleUse G v :=
  byContradiction fun bad =>
    (Nat.not_lt.mpr (P.pair_mass Q same diff full (surface_rim surface) bad).2.2) lt

end Xinghan.Joint
