import CoherentCircuit
import CoherentSquare

/-!
# 同一面片上多组固定对边的共同变化

先固定各分量对边的方向、重数及一张没有 owner 的面表，再把内部反向边成对消掉。
这张空间证书不读初态。对任意两份完成十步的轨迹，分量净量之差的有向和等于
剩余边界上两份时间权之差的积分。剩余边界可以有多个连通分量。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (Edge Face sides stamp)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color}
  {σ τ : Bits G v x l c} {fs : List (Face V)}
  {pos neg : List (K G v x l c)} {outer : List (Edge V)}

noncomputable def Setup.collarEdges (P : Setup G v x l f c) (fs : List (Face V))
    (L : List (K G v x l c)) := L.flatMap fun i => fs.flatMap (P.collarAt i)

/-- pos 按原方向，neg 逐边反向。所选面片可以为空。
    重排计入所有重数，包括两个分量之间直接抵消的一对反向边。 -/
def Setup.Patch (P : Setup G v x l f c) (fs : List (Face V))
    (pos neg : List (K G v x l c)) (outer : List (Edge V)) : Prop :=
  ∃ sheet : List (Face V), ∃ inside : List (Edge V),
    sheet.Sublist fs ∧
    (∀ r ∈ sheet, P.owner r.1 = none ∧ P.owner r.2.1 = none ∧ P.owner r.2.2 = none) ∧
    (sheet.flatMap sides ++ P.collarEdges fs pos ++
      (P.collarEdges fs neg).map Prod.swap).Perm (outer ++ inside ++ inside.map Prod.swap)

theorem Setup.collar_line (P : Setup G v x l f c) (h : P.live σ)
    (surface : Surface (cut G v).edge x fs) (L : List (K G v x l c)) :
    lineSum (P.weight σ) (P.collarEdges fs L) = (L.map (P.net fs σ)).sum := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [Setup.collarEdges,List.flatMap_cons,line_join,List.map_cons,List.sum_cons]
    rw [P.collar_sum h surface i]
    exact congrArg (_ + ·) ih

theorem Setup.sheet_zero (P : Setup G v x l f c) (h : P.live σ)
    (surface : Surface (cut G v).edge x fs) {sheet : List (Face V)}
    (sub : sheet.Sublist fs)
    (free : ∀ r ∈ sheet, P.owner r.1 = none ∧ P.owner r.2.1 = none ∧ P.owner r.2.2 = none) :
    lineSum (P.weight σ) (sheet.flatMap sides) = 0 := by
  apply Ten.sum_faces
  intro r m
  obtain ⟨ab,bd,da⟩ := surface.1 r (sub.subset m)
  obtain ⟨a,b,d⟩ := free r m
  exact P.weight_flat h _ _ _ ab bd da (P.hole_empty σ a) (P.hole_empty σ b) (P.hole_empty σ d)

/-- 整张空间证书上的积分恒等式，适用于每一份完成轨迹。 -/
theorem Setup.patch_line (P : Setup G v x l f c) (h : P.live σ)
    (surface : Surface (cut G v).edge x fs) (patch : P.Patch fs pos neg outer) :
    (pos.map (P.net fs σ)).sum - (neg.map (P.net fs σ)).sum =
      lineSum (P.weight σ) outer := by
  obtain ⟨sheet,inside,sub,free,perm⟩ := patch
  let W := fun e : Edge V => P.weight σ e.1 e.2
  have rev (us : List (Edge V)) :
      lineSum (P.weight σ) (us.map Prod.swap) = -lineSum (P.weight σ) us :=
    Ten.sum_opposite W (P.weight_skew σ) us
  have balance : lineSum (P.weight σ) (sheet.flatMap sides ++ P.collarEdges fs pos ++
      (P.collarEdges fs neg).map Prod.swap) =
      lineSum (P.weight σ) (outer ++ inside ++ inside.map Prod.swap) :=
    Ten.perm_sum (perm.map W)
  rw [line_join,line_join,line_join,line_join,rev,rev,P.sheet_zero h surface sub free,
    P.collar_line h surface,P.collar_line h surface] at balance
  omega

/-- 对不同分量的有向和，先在同一个面片上消去内部边，再读外边的时间权差。 -/
theorem Setup.patch_change (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (patch : P.Patch fs pos neg outer) :
    (pos.map (fun i => P.net fs σ i - P.net fs τ i)).sum -
      (neg.map (fun i => P.net fs σ i - P.net fs τ i)).sum =
    lineSum (fun b d => P.weight σ b d - P.weight τ b d) outer := by
  rw [line_difference,← P.patch_line hs surface patch,← P.patch_line ht surface patch,
    ← ReturnWalsh.sum_diff pos (P.net fs σ) (P.net fs τ),
    ← ReturnWalsh.sum_diff neg (P.net fs σ) (P.net fs τ)]
  omega

theorem Setup.patch_stamp (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (patch : P.Patch fs pos neg outer)
    (same : ∀ e ∈ outer, stamp (P.history σ e.1) = stamp (P.history τ e.1) ∧
      stamp (P.history σ e.2) = stamp (P.history τ e.2)) :
    (pos.map (fun i => P.net fs σ i - P.net fs τ i)).sum -
      (neg.map (fun i => P.net fs σ i - P.net fs τ i)).sum = 0 := by
  rw [P.patch_change hs ht surface patch]
  apply SignCube.sum_zero
  intro e m
  simp [Setup.weight,(same e m).1,(same e m).2]

theorem Setup.patch_history (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (patch : P.Patch fs pos neg outer)
    (same : ∀ e ∈ outer, P.history σ e.1 = P.history τ e.1 ∧ P.history σ e.2 = P.history τ e.2) :
    (pos.map (fun i => P.net fs σ i - P.net fs τ i)).sum -
      (neg.map (fun i => P.net fs σ i - P.net fs τ i)).sum = 0 :=
  P.patch_stamp hs ht surface patch
    (fun e m => ⟨congrArg stamp (same e m).1,congrArg stamp (same e m).2⟩)


/-- 沿一个分量的全部固定对边，任意顶点势的差之和都为零。
    这里不要求先把这张有向边表拆成若干条首尾相接的路。 -/
theorem Setup.collar_gradient (P : Setup G v x l f c) (h : P.live σ)
    (surface : Surface (cut G v).edge x fs) (i : K G v x l c) (ψ : V → Int) :
    lineSum (fun b d => ψ d - ψ b) (fs.flatMap (P.collarAt i)) = 0 := by
  let W := fun b d => P.weight σ b d - (ψ d - ψ b)
  have one (a b d : V) :
      lineSum W (P.oppositeAt i a b d) = P.cornerAt σ i (fun _ => ψ) a b d := by
    cases ha : P.owner a <;> cases hb : P.owner b <;> cases hd : P.owner d <;>
      simp [Setup.oppositeAt,Setup.cornerAt,Flux.residue,ha,hb,hd,lineSum,W] <;> split <;> simp
  have many (T : List (Face V)) : lineSum W (T.flatMap (P.collarAt i)) =
      (T.map (P.faceAt σ i (fun _ => ψ))).sum := by
    induction T with
    | nil => rfl
    | cons r T ih =>
      rw [List.flatMap_cons,line_join,ih,List.map_cons,List.sum_cons]
      simp only [Setup.collarAt,line_join,one,Setup.faceAt]
  have eq := many fs
  change lineSum (fun b d => P.weight σ b d - (ψ d - ψ b)) _ = _ at eq
  rw [line_difference,← P.net_formula h surface i (fun _ => ψ)] at eq
  have raw : lineSum (P.weight σ) (fs.flatMap (P.collarAt i)) = P.net fs σ i :=
    (P.collar_sum h surface i).symm
  omega

theorem Setup.patch_gradient (P : Setup G v x l f c) (h : P.live σ)
    (surface : Surface (cut G v).edge x fs) (patch : P.Patch fs pos neg outer)
    (ψ : V → Int) : lineSum (fun b d => ψ d - ψ b) outer = 0 := by
  let W := fun b d => ψ d - ψ b
  have vanish (L : List (K G v x l c)) : lineSum W (P.collarEdges fs L) = 0 := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [Setup.collarEdges,List.flatMap_cons,line_join]
      have first : lineSum W (fs.flatMap (P.collarAt i)) = 0 := P.collar_gradient h surface i ψ
      rw [first,Int.zero_add]
      exact ih
  obtain ⟨sheet,inside,_,_,perm⟩ := patch
  have empty : lineSum W (sheet.flatMap sides) = 0 := by
    apply Ten.sum_faces
    intro r _
    dsimp only [W]
    omega
  have rev (us : List (Edge V)) : lineSum W (us.map Prod.swap) = -lineSum W us :=
    Ten.sum_opposite (fun e => W e.1 e.2) (fun _ _ => by dsimp only [W]; omega) us
  have eq : lineSum W (sheet.flatMap sides ++ P.collarEdges fs pos ++
      (P.collarEdges fs neg).map Prod.swap) =
      lineSum W (outer ++ inside ++ inside.map Prod.swap) :=
    Ten.perm_sum (perm.map (fun e => W e.1 e.2))
  rw [line_join,line_join,line_join,line_join,rev,rev,empty,vanish,vanish] at eq
  change lineSum W outer = 0
  omega

/-- 即使剩余边界上的时刻发生变化，只要两份权的差来自共同顶点势，
    整组分量的有向净量也保持不变。 -/
theorem Setup.patch_potential (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (patch : P.Patch fs pos neg outer)
    (pot : Flux.Integrates (fun b d => (b,d) ∈ outer)
      (fun b d => P.weight σ b d - P.weight τ b d)) :
    (pos.map (fun i => P.net fs σ i - P.net fs τ i)).sum -
      (neg.map (fun i => P.net fs σ i - P.net fs τ i)).sum = 0 := by
  obtain ⟨ψ,eq⟩ := pot
  rw [P.patch_change hs ht surface patch]
  refine Eq.trans ?_ (P.patch_gradient hs surface patch ψ)
  exact congrArg List.sum (List.map_congr_left fun e m => eq _ _ m)

end Xinghan.Joint
