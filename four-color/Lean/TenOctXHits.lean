import TenOctX

/-!
# 原起点的全部入口

把时刻 3 读 D 的端点统一压至第四级，得到模四的第二个整数势。
原起点命中的全部入口均占用两次边数。与共同入口的估计联立，
八项非零异侧表在原起点恰有两个入口，一个保留，一个消失。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time Stamp Across)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Ten.Face V)}

theorem level_four_limit {U W : Stamp} {p q : Prop} (m : Across U W)
    (off : ¬ p) (common : q → ¬ W 1) :
    let r := sixLevel W True - sixLevel U True - 4 * unitOf (U 6 ∧ ¬ U 3 ∧ W 3)
    let n := unitOf p + unitOf q
    r + n ≤ 1 ∧ -r + n ≤ 1 := by
  have low := m.zero
  have high := m.off0
  have sep := m.pair.1 3
  have sep' := m.pair.1 4
  have left := m.left 3
  have left' := m.left 4
  have right := m.right 3
  have first : ¬ U 3 → ¬ W 3 → W 1 :=
    fun h => Ten.first_window m.left m.pair m.zero h (mt m.gate.1 h)
  have last : ¬ W 4 → ¬ U 4 → U 6 :=
    fun h k => Ten.last_window m.right m.pair m.seven h k (mt m.gate.2 h)
  have mid : ¬ U 3 → ¬ W 3 → U 4 ∨ W 4 :=
    fun h => Ten.middle_window m.pair (m.left 0 m.zero).2 h (mt m.gate.1 h)
  simp only [sixLevel,low,high,ite_true,ite_false,unitOf,off]
  grind only

noncomputable def Setup.oldCount (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) : Int :=
  lineSum (fun a _ => unitOf (runHit G v x f (P.start σ) 0 a)) (fs.flatMap (P.collarAt i))

noncomputable def Setup.levelFour (P : Setup G v x l f c) (σ : Bits G v x l c)
    (a : V) := sixLevel (stamp (P.history σ a)) True

theorem Setup.jumpFour_forward (P : Setup G v x l f c) (hs : P.live σ)
    (go : P.out σ i ≠ σ i) (ab : P.collar i a b)
    (p : stamp (P.history σ a) 0) (q : stamp (P.history σ b) 7) :
    let r := 4 * P.flow σ a b + P.levelFour σ b - P.levelFour σ a
    let n := unitOf (runHit G v x f (P.start σ) 0 a) + unitOf (runHit G v x f (P.start σ) 0 b)
    r + n ≤ 1 ∧ -r + n ≤ 1 := by
  have ba := P.collar_symm ab
  have m := P.across_step hs go ab p q
  have off : ¬ runHit G v x f (P.start σ) 0 a := fun t => ((P.opening hs ab).1.mp t).1 p
  have shared (t : runHit G v x f (P.start σ) 0 b) :
      ¬ stamp (P.history σ b) 1 := ((P.opening hs ba).1.mp t).2
  have r := level_four_limit m off shared
  have b0 := m.off0
  unfold Setup.levelFour Setup.flow Setup.moveEvent
  simp only [b0,p,false_and,true_and,show unitOf False = 0 by simp [unitOf]]
  omega

theorem Setup.four_budget (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (op : P.opposed fs σ i) (nz : P.net fs σ i ≠ 0) :
    4 * (P.net fs σ i / 10).natAbs + 2 * P.oldCount fs σ i ≤
      ((fs.flatMap (P.collarAt i)).length : Int) := by
  have go : P.out σ i ≠ σ i := fun eq => nz (P.net_zero fs eq)
  let k u := unitOf (runHit G v x f (P.start σ) 0 u)
  let ψ u := P.levelFour σ u
  have bound (L : List (Ten.Edge V)) (sub : L ⊆ fs.flatMap (P.collarAt i)) :
      let r := 4 * lineSum (P.flow σ) L + lineSum (fun u w => ψ w - ψ u) L
      let n := 2 * lineSum (fun u _ => k u) L + lineSum (fun u w => k w - k u) L
      r + n ≤ (L.length : Int) ∧ -r + n ≤ (L.length : Int) := by
    induction L with
    | nil => exact ⟨Int.le_refl _,Int.le_refl _⟩
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      have m : (a,b) ∈ fs.flatMap (P.collarAt i) := sub List.mem_cons_self
      have ab := P.mem_collar surface m
      have ba := P.collar_symm ab
      have u := P.collar_avoid hs ab
      have w := P.collar_avoid hs ba
      have tail := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      simp only [line_cons,List.length_cons,ψ,k] at tail ⊢
      by_cases p : stamp (P.history σ a) 0
      · have q := (Ten.seven_edge (P.collar_pair hs ab) u w).resolve_left
          (fun t => op a b m (iff_of_true p t))
        have h := P.jumpFour_forward hs go ab p q
        omega
      · have q := (Ten.zero_edge (P.collar_pair hs ab) u w).resolve_left p
        have r : stamp (P.history σ a) 7 := byContradiction fun t => op a b m (iff_of_false p t)
        have h := P.jumpFour_forward hs go ba q r
        have rev : P.flow σ b a = -P.flow σ a b := by unfold Setup.flow; omega
        omega
  have r := bound _ (fun _ m => m)
  rw [P.collar_gradient hs surface i ψ,P.collar_gradient hs surface i k] at r
  rw [P.flow_net hs surface go op]
  unfold Setup.oldCount
  unfold k at r
  omega

/-- 原起点命中，翻后未命中。 -/
def Setup.lostGate (P : Setup G v x l f c) (σ : Bits G v x l c) (i : K G v x l c)
    (u : V) :=
  runHit G v x f (P.start σ) 0 u ∧ ¬ runHit G v x f (P.start (toggleAt i σ)) 0 u

theorem Setup.lostGate_count (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) :
    lineSum (fun a _ => unitOf (P.lostGate σ i a)) (fs.flatMap (P.collarAt i)) =
      P.oldCount fs σ i - P.dualCount fs σ i := by
  unfold Setup.oldCount Setup.dualCount
  rw [← line_difference]
  unfold lineSum
  congr 1
  apply List.map_congr_left
  rintro ⟨a,b⟩ _
  change unitOf (P.lostGate σ i a) =
    unitOf (runHit G v x f (P.start σ) 0 a) - unitOf (P.dualHit σ i a)
  by_cases h : runHit G v x f (P.start σ) 0 a <;>
    by_cases k : runHit G v x f (P.start (toggleAt i σ)) 0 a <;>
    simp [Setup.lostGate,Setup.dualHit,h,k,unitOf]

/-- 原起点的命中点恰为两个。其中一个与翻动后的起点共用同一条路径前缀，
另一个在翻动后失去命中，且是定向事件的端点。 -/
theorem Setup.oct_pair (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (op : P.opposed fs σ i)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8) :
    P.oldCount fs σ i = 2 ∧ P.dualCount fs σ i = 1 ∧
    ∃ b d z t, P.gateAt fs i b d ∧ P.moveEvent σ d b ∧ P.lostGate σ i b ∧
      P.gateAt fs i z t ∧ P.sharedPrefix σ i z ∧ z ≠ b ∧
      ∀ u w, P.gateAt fs i u w →
        (runHit G v x f (P.start σ) 0 u ↔ u = b ∨ u = z) := by
  obtain ⟨_,val,one,_⟩ := P.oct_single hs ht surface links op nz small
  obtain ⟨b,d,z,t,bd,event,old,lost,zt,ne,path,_⟩ := P.flow_bypass hs ht surface links op nz
  have common := P.prefix_hits path
  have dual := (P.dualCount_one hs surface zt common).2 one
  have fixed := P.flagCount_one (P.lostGate σ i) hs surface bd ⟨old,lost⟩
  rw [P.lostGate_count] at fixed
  have bound := P.four_budget hs surface op nz
  have two : P.oldCount fs σ i = 2 := by omega
  refine ⟨two,one,b,d,z,t,bd,event,⟨old,lost⟩,zt,path,ne,fun u w g => ⟨fun h => ?_,?_⟩⟩
  · by_cases k : runHit G v x f (P.start (toggleAt i σ)) 0 u
    · exact .inr (dual _ _ g ⟨h,k⟩)
    · exact .inl (fixed.2 (by omega) _ _ g ⟨h,k⟩)
  · rintro (rfl|rfl)
    · exact old
    · exact common.1

/-- 每个定向事件都使用失去命中的一端。正向数出边，反向数入边，
由边表的两个边际相等，失去的入口数至少为净流绝对值。 -/
theorem Setup.loss_budget (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (op : P.opposed fs σ i) (nz : P.net fs σ i ≠ 0) :
    ((P.net fs σ i / 10).natAbs : Int) ≤ P.oldCount fs σ i - P.dualCount fs σ i := by
  have go : P.out σ i ≠ σ i := fun eq => nz (P.net_zero fs eq)
  let f u := unitOf (P.lostGate σ i u)
  have bound {u z} (e : P.collar i u z) : P.flow σ u z ≤ f u := by
    have h := unit_nonneg (P.moveEvent σ u z)
    unfold Setup.flow
    by_cases ev : P.moveEvent σ z u
    · have lost : P.lostGate σ i u :=
        P.lost_opening hs ht e ev.2.2.2 ev.2.1 ev.1
      have one : f u = 1 := by simp [f,unitOf,lost]
      have pos : unitOf (P.moveEvent σ z u) = 1 := by simp [unitOf,ev]
      omega
    · have zero : unitOf (P.moveEvent σ z u) = 0 := by simp [unitOf,ev]
      have nn : 0 ≤ f u := unit_nonneg _
      omega
  have total (L : List (Ten.Edge V)) (sub : L ⊆ fs.flatMap (P.collarAt i)) :
      let n := lineSum (fun a _ => f a) L
      lineSum (P.flow σ) L ≤ n ∧
      -lineSum (P.flow σ) L ≤ n + lineSum (fun a b => f b - f a) L := by
    induction L with
    | nil => exact ⟨Int.le_refl _,Int.le_refl _⟩
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      have m : (a,b) ∈ fs.flatMap (P.collarAt i) := sub List.mem_cons_self
      have ab := P.mem_collar surface m
      have u := bound ab
      have w := bound (P.collar_symm ab)
      have rev : P.flow σ b a = -P.flow σ a b := by unfold Setup.flow; omega
      have tail := ih (fun _ n => sub (List.mem_cons_of_mem _ n))
      simp only [line_cons]
      omega
  have all := total _ (fun _ m => m)
  rw [P.collar_gradient hs surface i f] at all
  unfold f at all
  rw [P.lostGate_count] at all
  rw [P.flow_net hs surface go op]
  omega

end Xinghan.Joint
