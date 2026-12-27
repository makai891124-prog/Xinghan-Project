import ThirteenLocalFan
import ThirteenSixteen

/-!
# 十二项临界情形的局部证书

若两行的非 BC 位固定，第一行有一次受阻的单翻，就能比较这两行。
若第二行正是单翻，只需这两份起点。没有对整张起点表量化受阻。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time Clock Avoid Stamp Edge)
open Xinghan.ReturnOrder (Frozen)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}

theorem Setup.local_reserve (P : Setup G v x l f c)
    (hs : P.live σ) (hs' : P.live (toggleAt i σ)) (τ : Bits G v x l c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (nz : P.outerSum fs σ i ≠ 0) :
    1 ≤ P.reserves fs σ τ i := by
  obtain ⟨_,_,z,u,_,_,_,gate,_,path,_⟩ := P.outer_bypass hs hs' surface links go nz
  have d : P.dualHit σ i z := P.prefix_hits path
  have r : P.reserve σ τ i z := Or.inl (P.dual_spare hs hs' d)
  exact (P.flagCount_one (P.reserve σ τ i) hs surface gate r).1

theorem Setup.local_pair_fourteen (P : Setup G v x l f c)
    (hs : P.live σ) (hs' : P.live (toggleAt i σ)) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.net fs σ i ≠ 0) (nz' : P.net fs τ i ≠ 0) :
    14 ≤ (fs.flatMap (P.collarAt i)).length := by
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have go' : P.out τ i ≠ τ i := fun h => nz' (P.net_zero fs h)
  by_cases n : P.innerSum fs σ i true = 0
  · have := P.inner_rigid hs ht surface go go' same same'
    have := P.integer_balance hs surface go true
    have := P.integer_balance ht surface go' true
    have := P.outer_reserve hs hs' ht surface go go' same same' diff
    have := P.local_reserve hs hs' τ surface links go (by omega)
    omega
  have := P.inner_two_rows hs ht surface go go' same same' diff
  omega

theorem Setup.local_same (P : Setup G v x l f c)
    (hs : P.live σ) (hs' : P.live (toggleAt i σ)) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ)
    (small : (fs.flatMap (P.collarAt i)).length < 14)
    (nz : P.net fs σ i ≠ 0) (nz' : P.net fs τ i ≠ 0) : σ i = τ i :=
  byContradiction fun diff =>
    Nat.not_le.mpr small (P.local_pair_fourteen hs hs' ht surface links same same' diff nz nz')

theorem Setup.local_twelve (P : Setup G v x l f c) (hi : i ∈ P.bc)
    (hs : P.live σ) (ht : P.live (toggleAt i σ))
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (small : (fs.flatMap (P.collarAt i)).length ≤ 12) :
    P.net fs σ i = 0 ∨ P.net fs (toggleAt i σ) i = 0 := by
  have fixed : Frozen P.bc σ (toggleAt i σ) :=
    fun _ h => ReturnOrder.set_off _ _ (fun e => h (e.symm ▸ hi))
  have diff : σ i ≠ toggleAt i σ i := by simp [toggleAt,ReturnOrder.set_at]
  apply or_iff_not_imp_left.mpr
  intro nz
  exact byContradiction fun nz' => diff
    (P.local_same hs ht ht surface links (fun _ _ => rfl) fixed (by omega) nz nz')

end Xinghan.Joint
