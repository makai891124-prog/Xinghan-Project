import ThirteenTogetherRows

/-! 把计数用于无重复的起点全表。 -/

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


def Panel.table (P : Panel G v x l f c) (S T : List (V → Color)) :=
  T.Nodup ∧ T ⊆ S ∧
    (∀ d, d ∈ T ↔ d ∈ S ∧ ¬Stuck5 G v x f d) ∧
    (∀ d ∈ T, Twin.Witness G v x l f d) ∧
    S.length ≤ 3*T.length ∧
    (S.length = 3*T.length →
      ∃ (y z : V → Color) (R : Panel G v x l f y) (U : Panel G v x l f z),
       Same (lanePin x l) c y ∧ Same (lanePin x l) c z ∧ mask y ≠ mask z ∧
       R.one_third U ∧ P.legal y ∧ P.legal z)

theorem Setup.table_of_bounds (P : Setup G v x l f c)
    (rim : RimLaw (cut G v).edge x)
    (cap : ∀ {y} (Q : Panel G v x l f y), P.panel.bilateral_cap Q)
    (nd : S.Nodup) (full : Full (cut G v).edge (lanePin x l) c S) :
    ∃ T, P.panel.table S T := by
  have self : P.panel.legal c := ⟨P.proper,fun _ _ => rfl⟩
  by_cases one : ∀ d, P.panel.legal d → mask d = mask c
  · have h (d) (m : d ∈ S) : d ∈ P.panel.space :=
      P.panel.space_spec.mpr ⟨(full _).mp m,one _ ((full _).mp m)⟩
    have pos := List.length_pos_of_mem ((full _).mpr self)
    refine ⟨S,nd,fun _ h => h,?_,fun d m => P.panel.one_block_clear one _ (h d m),
      by omega,by omega⟩
    intro d
    exact ⟨fun m => ⟨m,fun j => (P.panel.send_five (h d m) j).2
      (one _ (P.panel.send_five (h d m) j).1)⟩,And.left⟩
  obtain ⟨y,m⟩ := not_forall.mp one
  obtain ⟨ok,diff⟩ := Classical.not_imp.mp m
  have Q : Panel G v x l f y :=
    ⟨P.wheel,P.finite,ok.1,Twin.chart_of_same P.chart ok.2,P.pair⟩
  have cover (d) (hd : P.panel.legal d) : mask d = mask c ∨ mask d = mask y := by
    obtain ⟨a,b,t⟩ := P.masks
    have h := t _ hd.1 hd.2
    have k := t _ P.proper (fun _ _ => rfl)
    have s := t _ ok.1 ok.2
    grind only
  obtain ⟨unique,incl,size,spec,w⟩ :=
    P.panel.together Q ok.2 (Ne.symm diff) cover nd full
  obtain ⟨lo,crit⟩ := P.panel.third_of_cap Q rim (cap Q) ok.2 (Ne.symm diff) cover
  refine ⟨_,unique,incl,spec,w,by rw [List.length_append]; omega,?_⟩
  intro equal
  rw [List.length_append] at equal
  rcases crit (by omega) with k|k
  · exact ⟨c,y,P.panel,Q,self.2,ok.2,Ne.symm diff,k,self,ok⟩
  exact ⟨y,c,Q,P.panel,ok.2,self.2,diff,k,ok,self⟩

end Xinghan.Joint
