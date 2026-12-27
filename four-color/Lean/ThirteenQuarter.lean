import ThirteenEarly

/-!
# 按原有五步程序计数出口

在指定的两个块中，至少有一个不小于另一块的块，至少半数的行
能在前五步离开，或走向这两个块以外。后一类的行数受外部容量限制。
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

theorem Panel.half_less_outside (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x) (same : Same (lanePin x l) c c')
    (diff : mask c ≠ mask c') (full : Full (cut G v).edge (lanePin x l) c S) :
    (Q.space.length ≤ P.space.length ∧
      P.space.length ≤ 2 * (P.early.length + (S.length - (P.space.length + Q.space.length)))) ∨
    (P.space.length ≤ Q.space.length ∧
      Q.space.length ≤ 2 * (Q.early.length + (S.length - (P.space.length + Q.space.length)))) := by
  have a := P.flow_bound Q same diff full
  have b := Q.flow_bound P (fun _ m => (same _ m).symm) (Ne.symm diff) (P.full_rebase Q same full)
  have := P.heavy_half Q rim
  omega

theorem Panel.full_two (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (same : Same (lanePin x l) c c') (cover : ∀ d, P.legal d → mask d = mask c ∨ mask d = mask c') :
    Full (cut G v).edge (lanePin x l) c (P.space ++ Q.space) := by
  intro d
  rw [List.mem_append]
  constructor
  · exact fun t => t.elim (fun h => (P.space_spec.mp h).1)
      (fun h => (P.close_space Q same h).1)
  intro ok
  rcases cover d ok with k|k
  · exact .inl (P.space_spec.mpr ⟨ok,k⟩)
  · exact .inr (Q.space_spec.mpr
      ⟨⟨ok.1,fun u m => (ok.2 u m).trans (same u m).symm⟩,k⟩)

theorem Panel.half_larger (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x) (same : Same (lanePin x l) c c')
    (diff : mask c ≠ mask c') (cover : ∀ d, P.legal d → mask d = mask c ∨ mask d = mask c') :
    (Q.space.length ≤ P.space.length ∧ P.space.length ≤ 2 * P.early.length) ∨
    (P.space.length ≤ Q.space.length ∧ Q.space.length ≤ 2 * Q.early.length) := by
  simpa only [List.length_append,Nat.sub_self,Nat.add_zero] using
    P.half_less_outside Q rim same diff (P.full_two Q same cover)

theorem Panel.one_block_clear (P : Panel G v x l f c)
    (only : ∀ d, P.legal d → mask d = mask c) : ∀ d ∈ P.space, Twin.Witness G v x l f d := by
  intro d m
  refine P.early_witness (P.early_spec.mpr ⟨m,?_⟩)
  exact fun jam => (P.send_five m jam).2 (only _ (P.send_five m jam).1)

/-- 无论一块或两块，都选到一个至少占全体一半、至少半数起点有出口的块。 -/
theorem Setup.select_large (P : Setup G v x l f c)
    (rim : RimLaw (cut G v).edge x)
    (nd : S.Nodup) (full : Full (cut G v).edge (lanePin x l) c S) :
    ∃ (y : V → Color) (R : Panel G v x l f y),
      Same (lanePin x l) c y ∧ S.length ≤ 2*R.space.length ∧
      R.space.length ≤ 2*R.early.length := by
  by_cases one : ∀ d, P.panel.legal d → mask d = mask c
  · have size := nd.length_le_of_subset (show S ⊆ P.panel.space from fun d h =>
      P.panel.space_spec.mpr ⟨(full d).mp h,one d ((full d).mp h)⟩)
    have sub : P.panel.space ⊆ P.panel.early := by
      intro d h
      exact P.panel.early_spec.mpr ⟨h,fun j => (P.panel.send_five h j).2
        (one _ (P.panel.send_five h j).1)⟩
    have := P.panel.space_nd.length_le_of_subset sub
    exact ⟨c,P.panel,fun _ _ => rfl,by omega⟩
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
  have whole := P.panel.full_two Q ok.2 cover
  have size : S.length ≤ P.panel.space.length + Q.space.length := by
    have sub : S ⊆ P.panel.space ++ Q.space := fun d h => (whole d).mpr ((full d).mp h)
    simpa only [List.length_append] using nd.length_le_of_subset sub
  rcases P.panel.half_larger Q rim ok.2 (Ne.symm diff) cover with t|t
  · exact ⟨c,P.panel,fun _ _ => rfl,by omega⟩
  exact ⟨y,Q,ok.2,by omega⟩

/-- 至多两种分组。T 是单块内可逐行取得五步见证的一组起点。 -/
theorem Setup.first_quarter (P : Setup G v x l f c)
    (rim : RimLaw (cut G v).edge x)
    (nd : S.Nodup) (full : Full (cut G v).edge (lanePin x l) c S) :
    ∃ T : List (V → Color), T.Nodup ∧ T ⊆ S ∧ S.length ≤ 4 * T.length ∧
      (∀ d ∈ T, ∀ e ∈ T, mask d = mask e) ∧ ∀ d ∈ T, Twin.Witness G v x l f d := by
  obtain ⟨y,R,same,m,n⟩ := P.select_large rim nd full
  exact ⟨R.early,R.space_nd.filter _,fun d h =>
      (full d).mpr (P.panel.close_space R same (R.early_spec.mp h).1).1,by omega,
    fun _ h _ k => (R.space_spec.mp (R.early_spec.mp h).1).2.trans
      (R.space_spec.mp (R.early_spec.mp k).1).2.symm,fun _ => R.early_witness⟩

theorem Setup.some_full (_P : Setup G v x l f c) :
    ∃ S, S.Nodup ∧ Full (cut G v).edge (lanePin x l) c S := by
  obtain ⟨T,full⟩ := finite_full (laneSupport x l) (cut G v).edge c
  obtain ⟨S,_,nd,mem⟩ := Clauses.select_unique T (fun _ => True)
  exact ⟨S,nd,fun d => by simpa only [mem d,and_true] using full d⟩

end Xinghan.Joint
