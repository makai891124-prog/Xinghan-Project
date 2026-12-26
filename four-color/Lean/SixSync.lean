import SixMarks

/-!
# 同步一侧的边权分解

两端在 0、7 时刻都由同一端读到 D。该端的角色只有 07、037、047。
047 边上的模五进位恰由另一端的根命中决定。将单点修正收进同一顶点势，
余下的边权是两个未命中指示量的反对称乘积。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (runHit)
open Xinghan.Twin (K)
open Xinghan.Ten (Time Stamp Sparse Pair Avoid stamp height recent winding)
open Xinghan.TenLocal (norm)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color}
  {σ : Bits G v x l c} {i : K G v x l c} {a b : V}


theorem Setup.syncH_of_not_four (P : Setup G v x l f c) (hs : P.live σ)
    (ab : P.collar i a b) (off : ¬ stamp (P.history σ a) 4) :
    P.syncH σ a = if ¬ stamp (P.history σ a) 3 ∧
      ¬ (stamp (P.history σ a) 2 ↔ stamp (P.history σ a) 5) then 1 else 0 := by
  by_cases h : stamp (P.history σ a) 3
  · have eq := (P.mid_bit hs ab).mp (.inl h)
    simp [Setup.syncH,eq,h]
  have ne := mt (P.mid_bit hs ab).mpr (not_or.mpr ⟨h,off⟩)
  simp [Setup.syncH,ne,h,(P.corner_hit hs ab h off).2]

theorem Setup.syncH_zero (P : Setup G v x l f c) (hs : P.live σ)
    (ab : P.collar i a b) (a₀ : stamp (P.history σ a) 0)
    (a₇ : stamp (P.history σ a) 7) : P.syncH σ a = 0 := by
  by_cases h : stamp (P.history σ a) 4
  · have eq := (P.mid_bit hs ab).mp (.inr h)
    simp [Setup.syncH,eq]
  have sp := (P.collar_clock hs ab).sparse
  have off₂ : ¬ stamp (P.history σ a) 2 := (sp 0 a₀).2
  have off₅ : ¬ stamp (P.history σ a) 5 := fun m => (sp 5 m).2 a₇
  rw [P.syncH_of_not_four hs ab h]
  simp [off₂,off₅]

theorem Setup.syncX_four (P : Setup G v x l f c) (hs : P.live σ)
    (ab : P.collar i a b) (a₀ : stamp (P.history σ a) 0) :
    P.syncX σ a = if stamp (P.history σ a) 4 then 1 else 0 := by
  have same : P.hitTwo σ a ↔ stamp (P.history σ a) 3 :=
    (P.early_hit hs ab a₀).trans (P.mid_three hs ab).1.symm
  by_cases on : stamp (P.history σ a) 4
  · have bc := (P.mid_bit hs ab).mp (.inr on)
    have off : ¬ stamp (P.history σ a) 3 := fun m => ((P.collar_clock hs ab).sparse 3 m).1 on
    simp [Setup.syncX,same,bc,off,on]
  simp [Setup.syncX,same,← P.mid_bit hs ab,on]

theorem sync_carry {U W : Stamp} (hu : Sparse U) (hw : Sparse W)
    (aw : Avoid W) (pair : Pair U W) (u₀ : U 0) (u₇ : U 7) (u₄ : U 4)
    (hi : recent W 4) :
    norm (height W - 2) =
      height W - 2 + 5 * (if ¬ W 3 ∧ ¬ (W 2 ↔ W 5) then 1 else 0) := by
  have u₃ : ¬ U 3 := fun m => (hu 3 m).1 u₄
  have w₄ := pair.1 4 u₄
  have lo : W 1 ∨ W 2 ∨ W 3 :=
    (pair.2 1).resolve_left (not_or.mpr ⟨(hu 0 u₀).1,not_or.mpr ⟨(hu 0 u₀).2,u₃⟩⟩)
  have bound₁ : ∃ j : Time, W j ∧ 1 ≤ j.val ∧ j.val ≤ 3 := by
    rcases lo with h|h|h
    · exact ⟨1,h,by decide⟩
    · exact ⟨2,h,by decide⟩
    · exact ⟨3,h,by decide⟩
  have bound₂ : ∃ k : Time, W k ∧ 5 ≤ k.val ∧ k.val ≤ 6 := by
    rcases hi.resolve_left w₄ with h|h
    · exact ⟨5,h,by decide⟩
    · exact ⟨6,h,by decide⟩
  obtain ⟨j,wj,j₁,j₃⟩ := bound₁
  obtain ⟨k,wk,k₅,k₆⟩ := bound₂
  have eq := Ten.two_bands hw aw (pair.1 0 u₀) (pair.1 7 u₇) wj wk j₁ j₃ (by omega) k₆
  have gap := Ten.sparse_apart hw wj wk (by omega)
  have ne : j ≠ k := fun e => by rw [e] at j₃; omega
  rw [Ten.height_two ne eq,eq 3,eq 2,eq 5]
  simp only [norm,Fin.ext_iff]
  split <;> omega

theorem sync_center {U W : Stamp} (hu : Sparse U) (hw : Sparse W)
    (au : Avoid U) (aw : Avoid W) (pair : Pair U W) (u₀ : U 0) (u₇ : U 7)
    (off : ¬ U 4) : winding U W = height W - height U := by
  rw [Ten.edge_endpoints u₀ u₇]
  rcases Ten.same_side_form hu au u₀ u₇ with h|h|h
  · have a := Ten.height_endpoints hu au u₀ u₇
    have b := Ten.neighbor_height h hw aw pair
    exact TenLocal.norm_small (by omega) (by omega)
  · have z : height U = 0 := by
      have mass := fun f => Ten.mass_three f (a := 0) (b := 3) (d := 7)
        (by decide) (by decide) (by decide) h
      rw [height,Ten.size,mass,mass]
      decide
    have bound : -2 ≤ height W ∧ height W ≤ 2 := TenLocal.norm_range _
    exact TenLocal.norm_small (by omega) (by omega)
  · exact (off ((h 4).mpr (.inr (.inl rfl)))).elim

theorem Setup.sync_weight (P : Setup G v x l f c) (hs : P.live σ)
    (ab : P.collar i a b) (a₀ : stamp (P.history σ a) 0)
    (a₇ : stamp (P.history σ a) 7) :
    P.weight σ a b = P.syncPot σ b - P.syncPot σ a +
      5 * (P.syncX σ a * P.syncH σ b - P.syncX σ b * P.syncH σ a) := by
  have hu := (P.collar_clock hs ab).sparse
  have hw := (P.collar_clock hs (P.collar_symm ab)).sparse
  have au := P.collar_avoid hs ab
  have aw := P.collar_avoid hs (P.collar_symm ab)
  have pair := P.collar_pair hs ab
  have b₀ := pair.1 0 a₀
  rw [P.syncX_four hs ab a₀,P.syncH_zero hs ab a₀ a₇]
  simp only [Setup.weight,Setup.syncPot,a₀,true_or,ite_true,b₀,false_or,Int.mul_zero,Int.sub_zero]
  by_cases on : stamp (P.history σ a) 4
  · have h : Ten.middle (stamp (P.history σ a)) 4 := by
      rcases Ten.same_side_form hu au a₀ a₇ with h|h|h
      · exact ((by decide : ¬ ((4 : Time) = 0 ∨ 4 = (7 : Time))) ((h 4).mp on)).elim
      · exact ((hu 3 ((h 3).mpr (.inr (.inl rfl)))).1 on).elim
      · exact h
    have two : height (stamp (P.history σ a)) = 2 := by
      have mass := fun f => Ten.mass_three f (a := 0) (b := 4) (d := 7)
        (by decide) (by decide) (by decide) h
      rw [height,Ten.size,mass,mass]
      decide
    rw [Ten.edge_endpoints a₀ a₇,two,ite_eq_left on,Int.one_mul]
    split
    next high =>
      rw [P.syncH_of_not_four hs (P.collar_symm ab) (pair.1 4 on)]
      exact sync_carry hu hw aw pair a₀ a₇ on high
    next => omega
  · have off : ¬ recent (stamp (P.history σ a)) 4 :=
      not_or.mpr ⟨on,not_or.mpr ⟨fun h => (hu 5 h).2 a₇,fun h => (hu 6 h).1 a₇⟩⟩
    rw [ite_eq_left ((pair.2 4).resolve_left off),ite_eq_right on,Int.zero_mul,Int.mul_zero,
      Int.add_zero]
    exact sync_center hu hw au aw pair a₀ a₇ on

end Xinghan.Joint
