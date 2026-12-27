import ThirteenSliceFill

/-!
# 计数结论及其等号

每个块都把自己的全部起点送去做第一次检查。最终着色不再固定五点。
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


theorem Panel.third_of_cap (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x) (both : P.bilateral_cap Q) (same : Same (lanePin x l) c c')
    (diff : mask c ≠ mask c') (cover : ∀ d, P.legal d → mask d = mask c ∨ mask d = mask c') :
    P.space.length + Q.space.length ≤ 3*(P.early.length + Q.early.length) ∧
    (3*(P.early.length + Q.early.length) = P.space.length + Q.space.length →
       P.one_third Q ∨ Q.one_third P) := by
  refine ⟨(P.ratio_floor Q both same diff cover).1,fun tight => ?_⟩
  rcases P.ratio_tight Q both same diff cover tight with ⟨a,b,d,s,t⟩|⟨a,b,d,s,t⟩
  · exact .inl (P.third_case Q rim a b d s t)
  exact .inr (Q.third_case P rim a b d s t)

theorem Panel.together (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (same : Same (lanePin x l) c c') (diff : mask c ≠ mask c')
    (cover : ∀ d, P.legal d → mask d = mask c ∨ mask d = mask c')
    (nd : S.Nodup) (full : Full (cut G v).edge (lanePin x l) c S) :
    (P.early ++ Q.early).Nodup ∧ (P.early ++ Q.early) ⊆ S ∧
    S.length = P.space.length + Q.space.length ∧
    (∀ d, d ∈ P.early ++ Q.early ↔ d ∈ S ∧ ¬Stuck5 G v x f d) ∧
    ∀ d ∈ P.early ++ Q.early, Twin.Witness G v x l f d := by
  have sep (a) (m : a ∈ P.space) (b) (n : b ∈ Q.space) : a ≠ b := by
    rintro rfl
    exact diff ((P.space_spec.mp m).2.symm.trans (Q.space_spec.mp n).2)
  have t := List.nodup_append.mpr ⟨P.space_nd,Q.space_nd,sep⟩
  have u := P.full_two Q same cover
  have size : S.length = (P.space ++ Q.space).length :=
    Nat.le_antisymm (nd.length_le_of_subset (fun _ h => (u _).mpr ((full _).mp h)))
      (t.length_le_of_subset (fun _ h => (full _).mpr ((u _).mp h)))
  have get (d) : d ∈ P.early ++ Q.early ↔ d ∈ S ∧ ¬Stuck5 G v x f d := by
    rw [List.mem_append,P.early_spec,Q.early_spec,full,← u,List.mem_append]
    grind only
  refine ⟨List.nodup_append.mpr ⟨P.space_nd.filter _,Q.space_nd.filter _,fun a h b k =>
     sep a (P.early_spec.mp h).1 b (Q.early_spec.mp k).1⟩,
    fun d h => ((get d).mp h).1,by rw [size,List.length_append],get,fun d h => ?_⟩
  exact (List.mem_append.mp h).elim P.early_witness Q.early_witness

end Xinghan.Joint
