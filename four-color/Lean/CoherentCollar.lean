import ReturnIndex

/-!
# 翻转与保向都在同一组 AD 对边上计算

先按初始投影固定所有自由 BC 分量。给定一个分量 i，把它的净量写成固定
对边上的和。保向的情形也有等式，只需比较挖去所有分量和独留 i 的两次环和。
因此两份完成轨迹若在这些对边上的时间权只差一个势，净量也相同。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface charge residue Integrates)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {u z : V}

variable {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Ten.Face V)}

noncomputable def Setup.net (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) : Int :=
  (fs.map (P.portion σ i (fun _ _ => 0))).sum

theorem Setup.net_zero (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (stay : P.out σ i = σ i) : P.net fs σ i = 0 := by
  apply SignCube.sum_zero
  intro r _
  exact ite_eq_right (fun e => (P.source_flip σ r e).2 stay)

/-- 保留所有自由 BC 记号，但去掉 i。 -/
noncomputable def Setup.skip (P : Setup G v x l f c) (i : K G v x l c) (u : V) :=
  if P.owner u = some i then none else P.owner u

theorem Setup.skip_some (P : Setup G v x l f c) {j : K G v x l c}
    (h : P.skip i u = some j) : P.owner u = some j := by
  unfold Setup.skip at h
  split at h
  · contradiction
  · exact h

theorem Setup.skip_balance (P : Setup G v x l f c) (h : P.live σ)
    (surface : Surface (cut G v).edge x fs) (stay : P.out σ i = σ i)
    (φ : K G v x l c → V → Int) :
    (fs.map (charge (P.skip i) (P.weight σ) φ)).sum = 10 := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch h.1
  have chd := Twin.chart_of_same ch sd
  have outside (u) (e : P.skip i u = none) : P.hole σ u = none := by
    unfold Setup.skip at e
    split at e
    next hit => simp [Setup.hole,hit,stay]
    next => exact P.hole_empty σ e
  refine Flux.flux_ten surface ?_ ?_ ?_ (P.weight_skew σ)
    (Ten.integer_lift.outer_ten (fun u => Ten.stamp (P.history σ u))
      (Ten.tape_rim P.wheel s.1 ch h.1 hd chd h.2)) φ
  · intro a b j k e aa bb
    have one := P.skip_some aa
    have two := P.skip_some bb
    exact Option.some.inj ((P.owners_along one e (P.owner_tag two).1).symm.trans two)
  · intro a b d ab bd da ha hb hd'
    exact P.weight_flat h a b d ab bd da (outside a ha) (outside b hb) (outside d hd')
  · intro j
    have pin : lanePin x l (x j) := .inr ⟨j,rfl⟩
    simp [Setup.skip,Setup.owner,tag_pin _ _ pin]

/-- 在初始分组中由 i 指定的角。只要一个角在 i 中，另外两个没有记号，
    就读取其对边权与势差之差。 -/
noncomputable def Setup.cornerAt (P : Setup G v x l f c) (σ : Bits G v x l c)
    (i : K G v x l c) (φ : K G v x l c → V → Int) (a b d : V) :=
  if P.owner a = some i then residue P.owner (P.weight σ) φ a b d else 0

noncomputable def Setup.faceAt (P : Setup G v x l f c) (σ : Bits G v x l c)
    (i : K G v x l c) (φ : K G v x l c → V → Int) (r : Ten.Face V) :=
  P.cornerAt σ i φ r.1 r.2.1 r.2.2 + P.cornerAt σ i φ r.2.1 r.2.2 r.1 +
    P.cornerAt σ i φ r.2.2 r.1 r.2.1

theorem Setup.corner_skip (P : Setup G v x l f c) (σ : Bits G v x l c)
    (i : K G v x l c) (φ : K G v x l c → V → Int) {a b d : V}
    (ab : (cut G v).edge a b) (da : (cut G v).edge d a) :
    residue (P.skip i) (P.weight σ) φ a b d + P.cornerAt σ i φ a b d =
      residue P.owner (P.weight σ) φ a b d := by
  by_cases ha : P.owner a = some i
  · simp [Setup.cornerAt,Setup.skip,ha,residue]
  · cases e : P.owner a with
    | none => simp [Setup.cornerAt,Setup.skip,e,residue]
    | some j =>
      have fix (u : V) (au : (cut G v).edge a u) : P.skip i u = P.owner u := by
        apply ite_eq_right
        intro k
        exact ha (P.owners_along k ((cut G v).symm au) (P.owner_tag e).1)
      have ae : P.skip i a = P.owner a := ite_eq_right ha
      simp only [Setup.cornerAt,ha,ite_false,Int.add_zero,residue,ae,fix b ab,fix d ((cut G v).symm da)]

theorem Setup.fixed_zero (P : Setup G v x l f c) (h : P.live σ)
    (surface : Surface (cut G v).edge x fs) (stay : P.out σ i = σ i)
    (φ : K G v x l c → V → Int) :
    (fs.map (P.faceAt σ i φ)).sum = 0 := by
  have eq : fs.map (fun r =>
      charge (P.skip i) (P.weight σ) φ r + P.faceAt σ i φ r) =
      fs.map (charge P.owner (P.weight σ) φ) := by
    apply List.map_congr_left
    intro r m
    obtain ⟨ab,bd,da⟩ := surface.1 r m
    have A := P.corner_skip σ i φ ab da
    have B := P.corner_skip σ i φ bd ab
    have D := P.corner_skip σ i φ da bd
    unfold charge Setup.faceAt
    omega
  have sum := congrArg List.sum eq
  rw [SignCube.sum_add fs (charge (P.skip i) (P.weight σ) φ) (P.faceAt σ i φ),
      P.skip_balance h surface stay φ,P.whole_balance h surface φ] at sum
  omega

theorem Setup.portion_corners (P : Setup G v x l f c) (σ : Bits G v x l c)
    (i : K G v x l c) (φ : K G v x l c → V → Int) (a b d : V) :
    let term := fun u y z => if P.hole σ u = some i then
      residue (P.hole σ) (P.weight σ) φ u y z else 0
    P.portion σ i φ (a,b,d) = term a b d + term b d a + term d a b := by
  cases ha : P.hole σ a <;> cases hb : P.hole σ b <;> cases hd : P.hole σ d <;>
    simp [Setup.portion,Setup.sourceKey,charge,residue,ha,hb,hd]

theorem Setup.turn_corner (P : Setup G v x l f c) (turn : P.out σ i ≠ σ i)
    (φ : K G v x l c → V → Int) {a b d : V}
    (ab : (cut G v).edge a b) (da : (cut G v).edge d a) :
    (if P.hole σ a = some i then residue (P.hole σ) (P.weight σ) φ a b d else 0)
      = P.cornerAt σ i φ a b d := by
  by_cases ha : P.owner a = some i
  · have hit := P.hole_iff.mpr ⟨ha,turn⟩
    have same (z) (e : (cut G v).edge a z) : P.hole σ z = P.owner z := by
      cases g : P.owner z with
      | none => exact P.hole_empty σ g
      | some j =>
        have k := P.owners_along ha e (P.owner_tag g).1
        rw [← Option.some.inj (k.symm.trans g)]
        exact P.hole_iff.mpr ⟨k,turn⟩
    rw [Setup.cornerAt,ite_eq_left ha,ite_eq_left hit]
    unfold residue
    rw [hit,ha,same b ab,same d ((cut G v).symm da)]
  · have miss : P.hole σ a ≠ some i := fun m => ha (P.hole_iff.mp m).1
    rw [Setup.cornerAt,ite_eq_right ha,ite_eq_right miss]

/-- 即使 i 未翻转，也能在固定的初始对边上计算净量。 -/
theorem Setup.net_formula (P : Setup G v x l f c) (h : P.live σ)
    (surface : Surface (cut G v).edge x fs) (i : K G v x l c)
    (φ : K G v x l c → V → Int) : P.net fs σ i = (fs.map (P.faceAt σ i φ)).sum := by
  by_cases stay : P.out σ i = σ i
  · rw [P.net_zero fs stay,P.fixed_zero h surface stay φ]
  rw [Setup.net,P.invariant h surface i _ φ]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨a,b,d⟩ m
  obtain ⟨ab,bd,da⟩ := surface.1 _ m
  change (cut G v).edge a b at ab
  change (cut G v).edge b d at bd
  change (cut G v).edge d a at da
  rw [P.portion_corners]
  dsimp only
  rw [P.turn_corner stay φ ab da,P.turn_corner stay φ bd ab,P.turn_corner stay φ da bd]
  rfl

theorem Setup.owner_across (P : Setup G v x l f c) {a b d : V}
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a)
    (ha : P.owner a = some i) (hb : P.owner b = none) (hd : P.owner d = none) :
    P.collar i b d := by
  have opposite (u : V) (e : (cut G v).edge a u) (out : P.owner u = none)
      (eq : mask c u = (f B).1) : False := by
    have same := P.owners_along ha e eq
    simp [out] at same
  exact ⟨opposite b ab hb,opposite d ((cut G v).symm da) hd,bd,a,ha,ab,da⟩

theorem Setup.corner_congr (P : Setup G v x l f c) {ψ : V → Int}
    (eq : ∀ b d, P.collar i b d → P.weight σ b d - P.weight τ b d = ψ d - ψ b)
    {a b d : V} (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    P.cornerAt σ i (fun _ => ψ) a b d = P.cornerAt τ i (fun _ _ => 0) a b d := by
  by_cases ha : P.owner a = some i
  · cases hb : P.owner b <;> cases hd : P.owner d <;>
      simp [Setup.cornerAt,residue,ha,hb,hd]
    have step := eq b d (P.owner_across ab bd da ha hb hd)
    omega
  · simp [Setup.cornerAt,ha]

/-- 检查权差是否为势差，仅需当前分量的 AD 对边。势可因分量而异。 -/
theorem Setup.net_integrates (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (pot : Integrates (P.collar i) (fun b d => P.weight σ b d - P.weight τ b d)) :
    P.net fs σ i = P.net fs τ i := by
  obtain ⟨ψ,eq⟩ := pot
  rw [P.net_formula hs surface i (fun _ => ψ),P.net_formula ht surface i (fun _ _ => 0)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r m
  obtain ⟨ab,bd,da⟩ := surface.1 r m
  unfold Setup.faceAt
  rw [P.corner_congr eq ab bd da,P.corner_congr eq bd da ab,P.corner_congr eq da ab bd]

theorem Setup.net_change (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (ne : P.net fs σ i ≠ P.net fs τ i) :
    ∃ b d, P.collar i b d ∧ P.weight σ b d ≠ P.weight τ b d := by
  apply byContradiction
  intro no
  apply ne
  apply P.net_integrates hs ht surface
  refine ⟨fun _ => 0,?_⟩
  intro b d e
  have eq : P.weight σ b d = P.weight τ b d := byContradiction fun h => no ⟨b,d,e,h⟩
  simp [eq]

theorem Setup.collar_symm (P : Setup G v x l f c) (e : P.collar i u z) :
    P.collar i z u := by
  obtain ⟨a,b,d,k,m,n,r⟩ := e
  exact ⟨b,a,(cut G v).symm d,k,m,(cut G v).symm r,(cut G v).symm n⟩

theorem Setup.net_vertex (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (ne : P.net fs σ i ≠ P.net fs τ i) :
    ∃ b d, P.collar i b d ∧ P.history σ b ≠ P.history τ b := by
  obtain ⟨b,d,e,k⟩ := P.net_change hs ht surface ne
  by_cases same : P.history σ b = P.history τ b
  · refine ⟨d,b,P.collar_symm e,?_⟩
    intro eq
    apply k
    unfold Setup.weight
    rw [same,eq]
  exact ⟨b,d,e,same⟩

theorem Setup.net_history (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (eq : ∀ b d, P.collar i b d → P.history σ b = P.history τ b) :
    P.net fs σ i = P.net fs τ i := by
  apply byContradiction
  intro ne
  obtain ⟨b,d,e,k⟩ := P.net_vertex hs ht surface ne
  exact k (eq b d e)

end Xinghan.Joint
