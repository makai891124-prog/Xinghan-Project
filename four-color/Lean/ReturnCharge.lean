import ReturnField

/-!
# 同一批对边的两次求和

预先按初始读数选出所有自由 BC 分量，不看哪些分量会翻转。
未加符号的对边和为 10。用初末两端该位的符号乘积加权后，和为 -10。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph Supports cut DoubleUse)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two)
open Xinghan.BitFiber
open Xinghan.Fixed (Wheel Good Stuck5 back5 lanePin laneSupport switchCube)
open Xinghan.Twin (K)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {u z : V}

variable {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i : K G v x l c}

open Xinghan.Flux (Surface charge residue)

theorem Setup.whole_balance (P : Setup G v x l f c) (h : P.live σ)
    {fs : List (Ten.Face V)} (surface : Surface (cut G v).edge x fs)
    (φ : K G v x l c → V → Int) :
    (fs.map (charge P.owner (P.weight σ) φ)).sum = 10 := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch h.1
  have chd := Twin.chart_of_same ch sd
  refine Flux.flux_ten surface ?_ ?_ ?_ (P.weight_skew σ)
    (Ten.integer_lift.outer_ten (fun u => Ten.stamp (P.history σ u))
      (Ten.tape_rim P.wheel s.1 ch h.1 hd chd h.2)) φ
  · intro a b i j e aa bb
    exact Option.some.inj ((P.owners_along aa e (P.owner_tag bb).1).symm.trans bb)
  · intro a b d ab bd da ha hb hd'
    apply P.weight_flat h a b d ab bd da <;> simp [Setup.hole,ha,hb,hd']
  · intro j
    have pin : lanePin x l (x j) := .inr ⟨j,rfl⟩
    simp [Setup.owner,tag_pin _ _ pin]

noncomputable def Setup.phase (P : Setup G v x l f c) (σ : Bits G v x l c) (a : V) : Int :=
  match P.owner a with
  | none => 1
  | some i => SignCube.sigma true (σ i) * SignCube.sigma true (P.out σ i)

noncomputable def Setup.signed_corner (P : Setup G v x l f c) (σ : Bits G v x l c)
    (φ : K G v x l c → V → Int) (a b d : V) :=
  P.phase σ a * residue P.owner (P.weight σ) φ a b d

theorem Setup.hole_empty (P : Setup G v x l f c) (σ : Bits G v x l c)
    (e : P.owner u = none) : P.hole σ u = none := by simp [Setup.hole,e]

theorem Setup.corner_sub (P : Setup G v x l f c) (σ : Bits G v x l c)
    (φ : K G v x l c → V → Int) {a b d : V}
    (ab : (cut G v).edge a b) (_bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    P.signed_corner σ φ a b d =
      residue P.owner (P.weight σ) φ a b d - 2 * residue (P.hole σ) (P.weight σ) φ a b d := by
  have ad : (cut G v).edge a d := (cut G v).symm da
  unfold Setup.signed_corner
  cases ha : P.owner a with
  | none => simp [residue,ha,P.hole_empty σ ha]
  | some i =>
    by_cases ne : P.out σ i = σ i
    · have empty : P.hole σ a = none := by simp [Setup.hole,ha,ne]
      have pos : P.phase σ a = 1 := by
        simp only [Setup.phase,ha,ne]
        cases σ i <;> rfl
      simp [residue,empty,pos]
    · have hit := P.hole_iff.mpr ⟨ha,ne⟩
      have neg : P.phase σ a = -1 := by
        simp only [Setup.phase,ha]
        have f₀ : ∀ b c : Bool, c ≠ b →
            SignCube.sigma true b * SignCube.sigma true c = -1 := by decide
        exact f₀ _ _ ne
      have same (z) (e : (cut G v).edge a z) : P.hole σ z = P.owner z := by
        cases g : P.owner z with
        | none => exact P.hole_empty σ g
        | some j =>
          have k := P.owners_along ha e (P.owner_tag g).1
          rw [← Option.some.inj (k.symm.trans g)]
          exact P.hole_iff.mpr ⟨k,ne⟩
      rw [neg]
      have eq : residue (P.hole σ) (P.weight σ) φ a b d =
          residue P.owner (P.weight σ) φ a b d := by
        unfold residue
        rw [hit,ha,same b ab,same d ad]
      rw [eq]
      omega


noncomputable def Setup.signed_face (P : Setup G v x l f c) (σ : Bits G v x l c)
    (φ : K G v x l c → V → Int) (r : Ten.Face V) :=
  P.signed_corner σ φ r.1 r.2.1 r.2.2 + P.signed_corner σ φ r.2.1 r.2.2 r.1 +
    P.signed_corner σ φ r.2.2 r.1 r.2.1

theorem Setup.signed_sub (P : Setup G v x l f c) (σ : Bits G v x l c)
    (φ : K G v x l c → V → Int) {fs : List (Ten.Face V)}
    (edges : ∀ r ∈ fs, (cut G v).edge r.1 r.2.1 ∧ (cut G v).edge r.2.1 r.2.2 ∧
      (cut G v).edge r.2.2 r.1) :
    (fs.map (P.signed_face σ φ)).sum =
    (fs.map (charge P.owner (P.weight σ) φ)).sum -
      2 * (fs.map (charge (P.hole σ) (P.weight σ) φ)).sum := by
  induction fs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨ab,bd,da⟩ := edges r List.mem_cons_self
    simp only [List.map_cons,List.sum_cons]
    rw [ih (fun q m => edges q (List.mem_cons_of_mem _ m)),Setup.signed_face,
      P.corner_sub σ φ ab bd da,P.corner_sub σ φ bd da ab,P.corner_sub σ φ da ab bd]
    unfold charge
    omega

/-- 对每份真实的两轮受阻实现，带符号与不带符号的总和正好相反。
    φ 可任意选择，也可恒为零。 -/
theorem Setup.signed_ten (P : Setup G v x l f c) (h : P.live σ)
    {fs : List (Ten.Face V)} (surface : Surface (cut G v).edge x fs)
    (φ : K G v x l c → V → Int) :
    (fs.map (P.signed_face σ φ)).sum = -10 := by
  rw [P.signed_sub σ φ surface.1,P.balance h surface φ,P.whole_balance h surface φ]
  rfl


end Xinghan.Joint
