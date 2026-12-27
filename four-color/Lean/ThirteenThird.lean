import ThirteenExitTable
import ThirteenDirection

/-!
# 至多两个块时，至少三分之一的起点有五步出口

不必给十步回返补一个全域置换。只在头五次都受阻的行上定义转移。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube Stuck5 runRole runHit paletteAt)
open Xinghan.Twin (K)
open Xinghan.Ten (border Time Follows)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {M N S : List (V → Color)} {p₁ p₂ : V → Color}


theorem Panel.both_caps (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x) : P.bilateral_cap Q :=
  ⟨P.pair_cap Q rim,by rw [Nat.max_comm]; exact Q.pair_cap P rim⟩

theorem Panel.two_rates (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x) (same : Same (lanePin x l) c c')
    (diff : mask c ≠ mask c') (cover : ∀ d, P.legal d → mask d = mask c ∨ mask d = mask c') :
    P.space.length + Q.space.length ≤ 3*(P.early.length + Q.early.length) ∧
    (P.space.length = Q.space.length → P.space.length ≤ P.early.length + Q.early.length) ∧
    (4*Q.space.length ≤ P.space.length ∨ 4*P.space.length ≤ Q.space.length →
      3*(P.space.length + Q.space.length) ≤ 5*(P.early.length + Q.early.length)) ∧
    (3*(P.early.length + Q.early.length) = P.space.length + Q.space.length →
      P.one_third Q ∨ Q.one_third P) := by
  obtain ⟨a,t⟩ := P.third_of_cap Q rim (P.both_caps Q rim) same diff cover
  obtain ⟨_,e,_,g⟩ := P.ratio_floor Q (P.both_caps Q rim) same diff cover
  have h := P.no_else Q same diff cover
  exact ⟨a,by omega,g,t⟩

theorem Panel.quarter_never (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x) (same : Same (lanePin x l) c c')
    (diff : mask c ≠ mask c') (cover : ∀ d, P.legal d → mask d = mask c ∨ mask d = mask c') :
    P.space.length + Q.space.length < 4*(P.early.length + Q.early.length) := by
  have lo := (P.two_rates Q rim same diff cover).1
  have p := P.space_pos
  omega

/-- S 为全部合法起点的无重复列表。T 恰好包含所有在前五次内退出的行。 -/
theorem Setup.first_third (P : Setup G v x l f c)
    (rim : RimLaw (cut G v).edge x)
    (nd : S.Nodup) (full : Full (cut G v).edge (lanePin x l) c S) :
    ∃ T, P.panel.table S T :=
  P.table_of_bounds rim (fun Q => P.panel.both_caps Q rim) nd full

theorem Setup.surface_third (P : Setup G v x l f c) {fs : List (Ten.Face V)}
    (surface : Flux.Surface (cut G v).edge x fs) :
    ∃ S T : List (V → Color), S.Nodup ∧ Full (cut G v).edge (lanePin x l) c S ∧
      T.Nodup ∧ T ⊆ S ∧
      (∀ d, d ∈ T ↔ d ∈ S ∧ ¬Stuck5 G v x f d) ∧
      (∀ d ∈ T, Twin.Witness G v x l f d) ∧
      S.length ≤ 3*T.length ∧ 0 < T.length := by
  obtain ⟨S,nd,g⟩ := P.some_full
  obtain ⟨T,n,m,e,w,h,_⟩ := P.first_third (surface_rim surface) nd g
  have pos := List.length_pos_of_mem ((g _).mpr ⟨P.proper,fun _ _ => rfl⟩)
  exact ⟨S,T,nd,g,n,m,e,w,h,by omega⟩

end Xinghan.Joint
