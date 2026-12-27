import ThirteenLocalEnd

/-!
# 从任意一份受阻记录提取外部路径的强制初值

相同前缀不必保留整个着色，只要沿这条路径的每个点仍属于 AC 即可。
这里完全不要求单翻邻行受阻。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface Integrates)
open Xinghan.Ten (stamp Time Edge)
open Xinghan.ReturnOrder (Frozen)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}


theorem Setup.direct_bc (P : Setup G v x l f c)
    (h : P.direct fs σ i) : i ∈ P.bc := by
  obtain ⟨_,_,_,_,_,e,_⟩ := h
  obtain ⟨_,my,_⟩ := e.2.2.2
  exact P.bc_iff.mpr ⟨_,my⟩

/-- 前缀上任何一点都可由多次路径访问共享。 -/
theorem Setup.direct_forces (P : Setup G v x l f c)
    (hs : P.live σ) (h : P.direct fs σ i)
    (ht : Fixed.Stuck5 G v x f (P.start τ))
    (preserve : ∀ u, P.along σ i p u → Two (P.start τ) (f A) (f C) u) :
    τ i = σ i := by
  obtain ⟨_,_,_,way,act⟩ := h
  exact byContradiction fun ne => P.action_forces hs ht (Ne.symm ne) act
    (Fixed.stay_inside way (fun u w => preserve u w))

/-- 固定外部的读数，任意改内部并使本位反向，必有前五次检查内的见证。 -/
theorem Setup.direct_exit (P : Setup G v x l f c)
    (hs : P.live σ) (h : P.direct fs σ i) (diff : σ i ≠ τ i)
    (agree : ∀ a, P.ext i a → P.start τ a = P.start σ a) : P.earlyWitness τ := by
  refine P.early_wins fun ht => diff (P.direct_forces hs h ht ?_).symm
  intro u path
  have m := Walk.ends path
  unfold Two
  rw [agree u m.1]
  exact m.2

theorem Setup.direct_toggle (P : Setup G v x l f c) (hs : P.live σ)
    (h : P.direct fs σ i) : P.earlyWitness (toggleAt i σ) :=
  P.direct_exit hs h (by simp [toggleAt,ReturnOrder.set_at])
    (fun _ e => (P.outer_common_color (P.direct_bc h) σ (P.ext_out e)).symm)

theorem Setup.direct_mix (P : Setup G v x l f c)
    (hs : P.live σ) (h : P.direct fs σ i) (diff : σ i ≠ τ i) :
    P.earlyWitness (P.mix i σ τ) :=
  P.direct_exit hs h (by rw [P.mix_inside (P.direct_bc h)]; exact diff) (P.mix_spec i σ τ).1

/-- 若另一份受阻行在本位相反，外部 AC 路上必有确定的 C→B 差异。 -/
theorem Setup.direct_change (P : Setup G v x l f c)
    (hs : P.live σ) (h : P.direct fs σ i)
    (ht : Fixed.Stuck5 G v x f (P.start τ))
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    ∃ j ∈ P.bc, j ≠ i ∧ σ j ≠ τ j ∧ ∃ u, P.owner u = some j ∧ P.ext i u ∧
      P.along σ i p u ∧ P.start σ u = f C ∧ P.start τ u = f B := by
  apply byContradiction
  intro no
  refine diff (P.direct_forces hs h ht ?_).symm
  intro u path
  have m := Walk.ends path
  apply byContradiction
  intro miss
  obtain ⟨j,mj,own,ne,old,new⟩ := P.changed_ac same same' m.2 miss
  exact no ⟨j,mj,fun e => P.ext_out m.1 (e ▸ own),ne,u,own,m.1,path,old,new⟩

end Xinghan.Joint
