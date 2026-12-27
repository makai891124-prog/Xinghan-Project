import ThirteenTraffic

/-!
# 先数能在前五次检查中离开的行，再数流向指定块以外的行

逃出的每一行都有原项目的 Twin.Witness。全体实现的大小没有
预先假设，列表的计数只用于定理陈述与证明。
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

noncomputable def Panel.early (P : Panel G v x l f c) :=
  P.space.filter fun d => decide (¬ Stuck5 G v x f d)

noncomputable def Panel.elsewhere (P : Panel G v x l f c) (Q : Panel G v x l f c') :=
  P.space.filter fun d => decide (Stuck5 G v x f d ∧ P.send d ∉ Q.space)

theorem Panel.early_spec (P : Panel G v x l f c) :
    d₁ ∈ P.early ↔ d₁ ∈ P.space ∧ ¬ Stuck5 G v x f d₁ := by simp [early]

theorem Panel.early_witness (P : Panel G v x l f c) (m : d₁ ∈ P.early) :
    Twin.Witness G v x l f d₁ := by
  obtain ⟨i,g⟩ := P.early_spec.mp m
  have k := (P.space_spec.mp i).1
  exact Twin.first_witness P.wheel P.finite k.1 (Twin.chart_of_same P.chart k.2) g

theorem Panel.else_spec (P : Panel G v x l f c) (Q : Panel G v x l f c') :
    d₁ ∈ P.elsewhere Q ↔ d₁ ∈ P.space ∧ Stuck5 G v x f d₁ ∧ P.send d₁ ∉ Q.space := by
  simp [elsewhere]

theorem Panel.split_rows (P : Panel G v x l f c) (Q : Panel G v x l f c') :
    P.space.length = P.early.length + (P.traffic Q).length + (P.elsewhere Q).length := by
  unfold early traffic elsewhere
  generalize P.space = xs
  induction xs with
  | nil => simp
  | cons d xs ih =>
    simp at ih
    by_cases j : Stuck5 G v x f d
    · by_cases t : P.send d ∈ Q.space <;> simp [j,t] <;> omega
    simp [j]
    omega

theorem Panel.flow_bound (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (same : Same (lanePin x l) c c') (diff : mask c ≠ mask c')
    (full : Full (cut G v).edge (lanePin x l) c S) :
    P.space.length + Q.space.length + (P.elsewhere Q).length ≤ S.length := by
  have sep : ∀ a ∈ P.space, ∀ b ∈ Q.space, a ≠ b := by
    rintro a m _ n rfl
    exact diff ((P.space_spec.mp m).2.symm.trans (Q.space_spec.mp n).2)
  have e : (P.elsewhere Q).Nodup := P.space_nd.filter _
  have m := Twin.inject_on_list e P.send (fun _ a _ b => P.inject_five
    ((P.else_spec Q).mp a).1 ((P.else_spec Q).mp a).2.1
    ((P.else_spec Q).mp b).1 ((P.else_spec Q).mp b).2.1)
  have apart : ∀ a ∈ P.space ++ Q.space, ∀ b ∈ (P.elsewhere Q).map P.send, a ≠ b := by
    rintro a ma b mb rfl
    obtain ⟨d,m,rfl⟩ := List.mem_map.mp mb
    obtain ⟨t,j,no⟩ := (P.else_spec Q).mp m
    exact (P.send_five t j).2 (P.space_spec.mp ((List.mem_append.mp ma).resolve_right no)).2
  have n := List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨P.space_nd,Q.space_nd,sep⟩,m,apart⟩
  have sub : P.space ++ Q.space ++ (P.elsewhere Q).map P.send ⊆ S := by
    intro d md
    apply (full _).mpr
    rcases List.mem_append.mp md with t|t
    · exact (List.mem_append.mp t).elim (fun h => (P.space_spec.mp h).1)
        (fun h => (P.close_space Q same h).1)
    obtain ⟨z,g,rfl⟩ := List.mem_map.mp t
    obtain ⟨k,l,_⟩ := (P.else_spec Q).mp g
    exact (P.send_five k l).1
  simpa only [List.length_append,List.length_map] using n.length_le_of_subset sub

theorem Panel.power_gap (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (lt : Q.space.length < P.space.length) : 2 * Q.space.length ≤ P.space.length := by
  unfold space at *
  rw [block_length,block_length] at lt ⊢
  have k : (ids (laneSupport x l) (cut G v).edge c').length <
      (ids (laneSupport x l) (cut G v).edge c).length := by
    apply byContradiction
    exact fun n => (Nat.not_lt.mpr (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt n))) lt
  rw [Nat.mul_comm,← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) k

/-- 在这两个块中，至少有一个较大或等大的块，把至少一半起点分给出口或这两块之外。 -/
theorem Panel.heavy_half (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (rim : RimLaw (cut G v).edge x) :
    (Q.space.length ≤ P.space.length ∧
      P.space.length ≤ 2 * (P.early.length + (P.elsewhere Q).length)) ∨
    (P.space.length ≤ Q.space.length ∧
      Q.space.length ≤ 2 * (Q.early.length + (Q.elsewhere P).length)) := by
  have g := P.split_rows Q
  have h := Q.split_rows P
  have t := P.traffic_limit Q rim
  have a := P.traffic_cap Q
  have b := Q.traffic_cap P
  have i := P.power_gap Q
  have j := Q.power_gap P
  omega

end Xinghan.Joint
