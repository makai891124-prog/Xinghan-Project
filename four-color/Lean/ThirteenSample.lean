import ThirteenSealAll

/-!
# 边界上的二分

p、q 的任何公共邻点，在每五步的两端严格交换 C、D。
不限制实现数或掩码数，不需要选择内部路径。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {S M N : List (V → Color)} {β : Bool}

theorem RimLaw.pq (rim : RimLaw (cut G v).edge x) (wheel : Fixed.Wheel G v x) :
    ∃ u, (cut G v).edge (x p) u ∧ (cut G v).edge (x q) u := by
  apply byContradiction
  intro no
  let W (a b : V) : Int := unitOf (a = x p ∧ b = x q) - unitOf (a = x q ∧ b = x p)
  have rev (a b) : W a b = -W b a := by
    have u : (a = x p ∧ b = x q) = (b = x q ∧ a = x p) := propext and_comm
    have t : (a = x q ∧ b = x p) = (b = x p ∧ a = x q) := propext and_comm
    unfold W
    rw [u,t]
    omega
  have zero {a b d} (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
      W a b = 0 := by
    have u : ¬ (a = x p ∧ b = x q) := by
      rintro ⟨rfl,rfl⟩
      exact no ⟨d,(cut G v).symm da,bd⟩
    have w : ¬ (a = x q ∧ b = x p) := by
      rintro ⟨rfl,rfl⟩
      exact no ⟨d,bd,(cut G v).symm da⟩
    simp [W,unitOf,u,w]
  have flat : lineSum W (border x) = 0 := by
    apply rim W rev
    intro a b d ab bd da
    rw [zero bd da,zero da ab,zero ab bd]
    rfl
  have nd : [x p,x q,x r,x s,x t].Nodup := wheel.rim.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨pq,pr,ps,pt⟩,⟨qr,qs,qt⟩,_⟩ := nd
  simp [lineSum,border,W,unitOf,pq,Ne.symm pq,Ne.symm pr,Ne.symm ps,Ne.symm pt,Ne.symm qr,
    Ne.symm qs,Ne.symm qt] at flat

def Panel.legal (_ : Panel G v x l f c) (d : V → Color) :=
  Good G v d ∧ Same (lanePin x l) c d

noncomputable def Panel.send (_ : Panel G v x l f c) (d : V → Color) :=
  back5 G v x f d l

variable {b₁ b₂ : V → Color}

theorem Panel.send_legal (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (ok : P.legal b₁) : P.legal (P.send b₁) := by
  obtain ⟨hd,fix⟩ := Fixed.back5_valid P.wheel P.finite ok.1
    (Twin.chart_of_same P.chart ok.2) (P.stuck bad ok.1 ok.2)
  exact ⟨hd,fun i m => (fix i m).trans (ok.2 i m)⟩

theorem Panel.send_inj (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (h : P.legal b₁) (k : P.legal b₂) (eq : P.send b₁ = P.send b₂) : b₁ = b₂ :=
  Fixed.back5_inj P.wheel P.finite h.1 (Twin.chart_of_same P.chart h.2) (P.stuck bad h.1 h.2)
    k.1 (Twin.chart_of_same P.chart k.2) (P.stuck bad k.1 k.2) eq

theorem Panel.pq_switch (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (ep : (cut G v).edge (x p) u) (eq : (cut G v).edge (x q) u)
    (h : P.legal b₁) : (P.send b₁ u = f C ↔ b₁ u = f D) ∧
      (P.send b₁ u = f D ↔ b₁ u = f C) := by
  have each {z} (ok : P.legal z) : z u = f C ∨ z u = f D := by
    have ch := Twin.chart_of_same P.chart ok.2
    obtain ⟨i,k⟩ := Fixed.named ch (z u)
    cases i with
    | A => exact (ok.1 _ _ ep ((ch.read p).trans k)).elim
    | B => exact (ok.1 _ _ eq ((ch.read q).trans k)).elim
    | C => exact .inl k.symm
    | D => exact .inr k.symm
  have first : P.send b₁ u = f C ↔ b₁ u = f D := Fixed.back5_q_d_iff P.wheel
    P.finite h.1 (Twin.chart_of_same P.chart h.2) (P.stuck bad h.1 h.2) eq
  have ne : f C ≠ f D := fun k => nomatch P.chart.separate k
  have one := each h
  have two := each (P.send_legal bad h)
  grind only

theorem Panel.pq_flip (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (ep : (cut G v).edge (x p) u) (eq : (cut G v).edge (x q) u)
    (h : P.legal b₁) : mask (P.send b₁) u ≠ mask b₁ u := by
  have iff (d) (hd : P.legal d) := Twin.q_mask_c hd.1
    (Twin.chart_of_same P.chart hd.2) P.pair eq
  have first := (P.pq_switch bad ep eq h)
  have m := iff b₁ h
  have n := iff (P.send b₁) (P.send_legal bad h)
  have ne : f C ≠ f D := fun k => nomatch P.chart.separate k
  intro same
  rw [same] at n
  have both := first.1.symm.trans (n.trans m.symm)
  have ch := Twin.chart_of_same P.chart h.2
  obtain ⟨j,k⟩ := Fixed.named ch (b₁ u)
  cases j with
  | A => exact h.1 _ _ ep ((ch.read p).trans k)
  | B => exact h.1 _ _ eq ((ch.read q).trans k)
  | C => exact ne (k.trans (both.mpr k.symm))
  | D => exact ne ((both.mp k.symm).symm.trans k.symm)

/-! 一个顶点上一种可行颜色，至少对应这一组的一半实现。 -/

noncomputable def Panel.space (_ : Panel G v x l f c) :=
  block (laneSupport x l) (cut G v).edge c

theorem Panel.space_nd (P : Panel G v x l f c) : P.space.Nodup :=
  block_nd _ _ _

theorem Panel.space_spec (P : Panel G v x l f c) :
    d₁ ∈ P.space ↔ P.legal d₁ ∧ mask d₁ = mask c := by
  rw [Panel.space,mem_block _ P.proper]
  exact and_assoc.symm

theorem Panel.space_code (P : Panel G v x l f c) (m : d₁ ∈ P.space) :
    ∃ σ, d₁ = P.start σ := by
  obtain ⟨t,_,eq⟩ := List.mem_map.mp m
  exact ⟨t,eq.symm⟩

theorem Panel.start_mem (P : Panel G v x l f c) (σ : Bits G v x l c) : P.start σ ∈ P.space :=
  (mem_block _ P.proper).mpr (valid P.proper _)

theorem Panel.space_pos (P : Panel G v x l f c) : 0 < P.space.length :=
  List.length_pos_of_mem (P.start_mem (fun _ => false))

theorem at_least_half {X : Type} (T : List X) (nd : T.Nodup)
    (test : X → Prop) (g : X → X) (inj : Function.Injective g)
    (right : ∀ a ∈ T, ¬ test a → g a ∈ T ∧ test (g a)) :
    T.length ≤ 2 * (T.filter fun a => decide (test a)).length := by
  let U := T.filter fun a => decide (¬ test a)
  let V := T.filter fun a => decide (test a)
  have sub : U.map g ⊆ V := by
    intro b h
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
    simp only [U,V,List.mem_filter,decide_eq_true_eq] at m ⊢
    exact right a m.1 m.2
  have e := (Twin.inject_on_list (L := U) (nd.filter _) g
    (fun _ _ _ _ h => inj h)).length_le_of_subset sub
  rw [List.length_map] at e
  have sum (L : List X) :
      (L.filter fun a => decide (test a)).length + (L.filter fun a => decide (¬ test a)).length =
      L.length := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      by_cases h : test a <;>
        simp only [List.filter_cons, List.length_cons,decide_eq_true_eq] <;>
        simp [h] at * <;> omega
  change T.length ≤ 2 * V.length
  have s : V.length + U.length = T.length := sum T
  omega

/-- 对补全部自由位，只有在给定颜色缺席时才使用其像。 -/
theorem Panel.large_slice (P : Panel G v x l f c) (σ : Bits G v x l c) (u : V) :
    ∃ M : List (V → Color), M.Nodup ∧ M ⊆ P.space ∧ P.space.length ≤ 2*M.length ∧
      ∀ d ∈ M, d u = P.start σ u := by
  let T := switchCube (ids (laneSupport x l) (cut G v).edge c)
  let test (τ : Bits G v x l c) := P.start τ u = P.start σ u
  let g (τ : Bits G v x l c) := fun i => !(τ i)
  have eq (τ) : g (g τ) = τ := by funext i; simp [g]
  have inj : Function.Injective g := fun {a b} e =>
    (eq a).symm.trans ((congrArg g e).trans (eq b))
  have nd : T.Nodup := Fixed.cube_nodup (ids_nd _ _ _)
  have move (τ) (_m : τ ∈ T) (k : ¬ test τ) : g τ ∈ T ∧ test (g τ) := by
    refine ⟨Fixed.cube_total (ids_all _ _ _) _,?_⟩
    cases h : tag (cut G v).edge (lanePin x l) c u with
    | none => simp [test,start,realize,h,BitFiber.read]
    | some i =>
      have ne : τ i ≠ σ i := fun w => k (by simp [test,start,realize,h,BitFiber.read,w])
      have ex : (!(τ i)) = σ i := (Bool.eq_not_of_ne ne.symm).symm
      simp [test,start,realize,h,BitFiber.read,g,ex]
  let L := T.filter fun a => @decide (test a) (Classical.propDecidable _)
  have half := at_least_half T nd test g inj move
  refine ⟨L.map P.start,Twin.inject_on_list (nd.filter _) _
    (fun _ _ _ _ h => encoding_inj _ _ _ h),?_,?_,?_⟩
  · exact List.map_subset _ List.filter_sublist.subset
  · change (T.map P.start).length ≤ _
    rw [List.length_map,List.length_map]
    exact half
  intro d m
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
  exact @of_decide_eq_true (test a) (Classical.propDecidable _) (List.mem_filter.mp h).2

/-!
# 二分后，每一侧的任意不重复样本最多占全体一半

样本可以只取原像，或者只取五步像，也可以是不相交的两种样本的并。
-/

def Panel.sample (P : Panel G v x l f c) (u : V) (β : Bool) (M : List (V → Color)) :=
  M.Nodup ∧ ∀ d ∈ M, P.legal d ∧ mask d u = β

theorem Panel.close_space (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (same : Same (lanePin x l) c c') (h : d₁ ∈ Q.space) :
    P.legal d₁ ∧ mask d₁ = mask c' := by
  obtain ⟨⟨ok,pin⟩,e⟩ := Q.space_spec.mp h
  exact ⟨⟨ok,fun a m => (pin a m).trans (same a m)⟩,e⟩

theorem Panel.from_space (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (same : Same (lanePin x l) c c') (u : V) :
    P.sample u (mask c' u) Q.space :=
  ⟨Q.space_nd,fun _ m => ⟨(P.close_space Q same m).1,
    congrFun (P.close_space Q same m).2 u⟩⟩

theorem Panel.sample.part (h : P.sample u β M) (nd : N.Nodup) (sub : N ⊆ M) :
    P.sample u β N :=
  ⟨nd,fun d m => h.2 d (sub m)⟩

theorem Panel.sample.join (h : P.sample u β M) (g : P.sample u β N)
    (apart : ∀ d ∈ M, d ∈ N → False) : P.sample u β (M ++ N) :=
  ⟨List.nodup_append.mpr ⟨h.1,g.1,fun d m _ n eq => apart d m (eq.symm ▸ n)⟩,
    fun d m => (List.mem_append.mp m).elim (h.2 d) (g.2 d)⟩

theorem Panel.sample.next (h : P.sample u β M) (bad : ¬ DoubleUse G v)
    (ep : (cut G v).edge (x p) u) (eq : (cut G v).edge (x q) u) :
    P.sample u (!β) (M.map P.send) := by
  refine ⟨Twin.inject_on_list h.1 P.send (fun _ m _ n =>
    P.send_inj bad (h.2 _ m).1 (h.2 _ n).1),?_⟩
  intro d m
  obtain ⟨a,i,rfl⟩ := List.mem_map.mp m
  obtain ⟨ok,bit⟩ := h.2 _ i
  exact ⟨P.send_legal bad ok,bit ▸ Bool.eq_not_of_ne (P.pq_flip bad ep eq ok)⟩

theorem Panel.sample.bound (h : P.sample u β M) (bad : ¬ DoubleUse G v)
    (ep : (cut G v).edge (x p) u) (eq : (cut G v).edge (x q) u)
    (full : Full (cut G v).edge (lanePin x l) c S) :
    2*M.length ≤ S.length := by
  have k := h.next bad ep eq
  have apart : ∀ a ∈ M, ∀ b ∈ M.map P.send, a ≠ b := by
    intro a ha b hb e
    have r := (h.2 a ha).2
    have t := (k.2 b hb).2
    rw [e,t] at r
    simp at r
  have nd := List.nodup_append.mpr ⟨h.1,k.1,apart⟩
  have sub : M ++ M.map P.send ⊆ S := by
    intro d m
    apply (full d).mpr
    exact (List.mem_append.mp m).elim (fun r => (h.2 _ r).1) (fun r => (k.2 _ r).1)
  have t := nd.length_le_of_subset sub
  rw [List.length_append,List.length_map] at t
  omega

theorem Panel.full_rebase (_P : Panel G v x l f c) (_Q : Panel G v x l f c')
    (same : Same (lanePin x l) c c') (full : Full (cut G v).edge (lanePin x l) c S) :
    Full (cut G v).edge (lanePin x l) c' S := by
  intro d
  rw [full d]
  exact and_congr_right fun _ => ⟨fun h u m => (h u m).trans (same u m).symm,
    fun h u m => (h u m).trans (same u m)⟩

end Xinghan.Joint
