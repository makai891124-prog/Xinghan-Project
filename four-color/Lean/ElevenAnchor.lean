import ElevenEight
import ElevenSideTrace

/-!
# 非零内项迫使同侧对边接回 r
全表均受阻时，逆像的存在使一个自由 AD 分量可以同时反转起点和末态。
若同侧边的一端在第五时刻属于 AD，且第四步未命中，这个反转做不到。
-/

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

theorem Setup.anchor_H (P : Setup G v x l f c) (all : ∀ s, P.live s)
    (ab : P.collar i a b) (on' : P.alignedAt σ a) (H : P.syncH σ a ≠ 0) :
    Reach (cut G v).edge c a (x Seat.r) := by
  have ma := (P.finite.2 _ _ ab.2.2.1).1
  rcases P.rim_link (all σ) ab.1 ma on' with ⟨k,ka⟩ | way
  · obtain ⟨τ,st,out⟩ := P.both_reverse all σ k
    have ba := P.collar_symm ab
    have onb := (P.align_iff (all σ) ab).mp on'
    have zero : ¬ stamp (P.history σ a) 0 :=
      fun h => H (P.syncH_zero (all σ) ab h (on'.mp h))
    have b₀ := (Ten.zero_edge (P.collar_pair (all σ) ab) (P.collar_avoid (all σ) ab)
      (P.collar_avoid (all σ) ba)).resolve_left zero
    have same : Reach (cut G v).edge c a b := by
      have eq : mask c a = mask c b := (Bool.eq_not_of_ne ab.1).trans (Bool.eq_not_of_ne ab.2.1).symm
      exact (here _ _ _).step (.inl ⟨ab.2.2.1,eq⟩) trivial
    have kb := (tag_eq (lanePin x l) same).symm.trans ka
    obtain ⟨o,q⟩ := P.reverse_seven (all σ) (all τ) ba kb st out b₀ (onb.mp b₀)
    have hh : mask (P.half σ) a ≠ (f B).1 ∧ ¬ runHit G v x f (P.start σ) 4 a := by
      apply byContradiction
      intro no
      exact H (ite_eq_right no)
    have hit := P.opposite_hit (all σ) (all τ) ba ab o q (not_or.mp (mt (P.mid_bit (all σ) ab).mp hh.1))
    simp [Setup.hitFour,hh.2] at hit
  · exact way

theorem Setup.inner_root (P : Setup G v x l f c) (all : ∀ s, P.live s)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (nz : P.innerSum fs σ i true ≠ 0) :
    ∃ a b, P.gateAt fs i a b ∧ P.collar i a b ∧ P.alignedAt σ a ∧
      P.syncH σ a ≠ 0 ∧ Reach (cut G v).edge c a (x Seat.r) := by
  apply byContradiction
  intro no
  have eq : lineSum (P.sameDet σ) (fs.flatMap (P.collarAt i)) = 0 := by
    apply SignCube.sum_zero
    rintro ⟨a,b⟩ m
    have ab := P.mem_collar surface m
    change P.sameDet σ a b = 0
    by_cases u : P.alignedAt σ a
    · have w := (P.align_iff (all σ) ab).mp u
      have H {a b} (g : P.gateAt fs i a b) (e : P.collar i a b) (s : P.alignedAt σ a) :
          P.syncH σ a = 0 := byContradiction fun n => no ⟨a,b,g,e,s,n,P.anchor_H all e s n⟩
      simp [Setup.sameDet,u,Setup.syncDet,H (.inl m) ab u,H (.inr m) (P.collar_symm ab) w]
    · exact ite_eq_right u
  rw [P.inner_on_collar (all σ) surface go] at eq
  omega

theorem Setup.inner_region (P : Setup G v x l f c) (all : ∀ s, P.live s)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (nz : P.innerSum fs σ i true ≠ 0) (my : P.owner y = some i) :
    P.rSide y := by
  obtain ⟨a,b,_,ab,_,_,path⟩ := P.inner_root all surface go nz
  obtain ⟨z,mz,za,_⟩ := ab.2.2.2
  exact (P.region_same ((P.pass_inside my mz).step (.inl za) (.inl ab.1))).mpr
    (Reduction.reverse_walk (P.pass_reach (.inl ab.1) path))

end Xinghan.Joint
