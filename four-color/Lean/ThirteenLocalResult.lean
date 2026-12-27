import ThirteenLocalPair

/-!
# 十二项与十四项只看各自的单翻邻居

十六项必要条件现在不再使用全表受阻。
两个相反初值若互为单翻，回到第一份时不另加假设。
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

theorem Setup.outer_rows (P : Setup G v x l f c)
    (hs : P.live σ) (hs' : P.live (toggleAt i σ)) (ht : P.live τ) (ht' : P.live (toggleAt i τ))
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.outerSum fs σ i ≠ 0) (nz' : P.outerSum fs τ i ≠ 0) :
    6 * (P.outerSum fs σ i).natAbs + 6 * (P.outerSum fs τ i).natAbs + 4 ≤
      (fs.flatMap (P.collarAt i)).length := by
  have := P.outer_reserve hs hs' ht surface go go' same same' diff
  have := P.spare_twice_local hs hs' ht ht' surface links go go' diff nz nz'
  omega

theorem Setup.local_sixteen (P : Setup G v x l f c)
    (hs : P.live σ) (hs' : P.live (toggleAt i σ)) (ht : P.live τ) (ht' : P.live (toggleAt i τ))
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.net fs σ i ≠ 0) (nz' : P.net fs τ i ≠ 0) :
    16 ≤ (fs.flatMap (P.collarAt i)).length := by
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have go' : P.out τ i ≠ τ i := fun h => nz' (P.net_zero fs h)
  by_cases n : P.innerSum fs σ i true = 0
  · have := P.inner_rigid hs ht surface go go' same same'
    have := P.integer_balance hs surface go true
    have := P.integer_balance ht surface go' true
    have := P.outer_rows hs hs' ht ht' surface links go go' same same' diff (by omega) (by omega)
    omega
  have := P.inner_two_rows hs ht surface go go' same same' diff
  omega

theorem Setup.local_fourteen (P : Setup G v x l f c) (hi : i ∈ P.bc)
    (hs : P.live σ) (ht : P.live (toggleAt i σ))
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (small : (fs.flatMap (P.collarAt i)).length < 16) :
    P.net fs σ i = 0 ∨ P.net fs (toggleAt i σ) i = 0 := by
  have fixed : Frozen P.bc σ (toggleAt i σ) :=
    fun _ h => ReturnOrder.set_off _ _ (fun e => h (e.symm ▸ hi))
  have diff : σ i ≠ toggleAt i σ i := by simp [toggleAt,ReturnOrder.set_at]
  have back : P.live (toggleAt i (toggleAt i σ)) := by rw [toggle_inverse]; exact hs
  apply or_iff_not_imp_left.mpr
  intro nz
  exact byContradiction fun nz' => Nat.not_le.mpr small
    (P.local_sixteen hs ht ht back surface links (fun _ _ => rfl) fixed diff nz nz')

/-- 只从一份指定起点寻找见证时，十二项不要求另一份起点的邻居受阻。 -/
theorem Setup.local_opposite (P : Setup G v x l f c)
    (hs : P.live σ) (hs' : P.live (toggleAt i σ)) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length < 16)
    (either : (fs.flatMap (P.collarAt i)).length ≤ 12 ∨ P.live (toggleAt i τ)) :
    P.net fs τ i = 0 := by
  apply byContradiction
  intro nz'
  rcases either with h|h
  · exact diff (P.local_same hs hs' ht surface links same same' (by omega) nz nz')
  exact Nat.not_le.mpr small (P.local_sixteen hs hs' ht h surface links same same' diff nz nz')

end Xinghan.Joint
