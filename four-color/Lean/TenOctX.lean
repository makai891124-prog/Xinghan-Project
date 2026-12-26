import SixIndex

/-!
# 多入口的六级整数势

时刻 0 在两份记录中都能由根到达的点，每次在对边表中出现，
都要占用一个入边和一个出边。这两条边不参与六级势修正后的环流。
全表异侧时，任一单位净量十至少另需六条边。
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

/-- 这里只比较两份实现各自的可达性，不预设路径相同。 -/
def Setup.dualHit (P : Setup G v x l f c) (σ : Bits G v x l c) (i : K G v x l c) (a : V) :=
  runHit G v x f (P.start σ) 0 a ∧ runHit G v x f (P.start (toggleAt i σ)) 0 a

noncomputable def sixLevel (U : Stamp) (hit : Prop) : Int :=
  if U 0 then (if U 3 then 2 else if U 4 then 4 else 0)
  else if U 3 then (if hit then 4 else 5)
  else if U 1 then (if U 4 then 1 else 3) else 2

theorem level_limit {U W : Stamp} {p q : Prop} (m : Across U W)
    (off : ¬ p) (common : q → ¬ W 1 ∧ (W 3 → U 4)) :
    let r := sixLevel W q - sixLevel U p - 6 * unitOf (U 6 ∧ ¬ U 3 ∧ W 3)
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

noncomputable def Setup.jumpSix (P : Setup G v x l f c) (σ : Bits G v x l c)
    (i : K G v x l c) (a b : V) : Int :=
  6 * P.flow σ a b + sixLevel (stamp (P.history σ b)) (P.dualHit σ i b) -
    sixLevel (stamp (P.history σ a)) (P.dualHit σ i a)

noncomputable def Setup.gateLoad (P : Setup G v x l f c) (σ : Bits G v x l c)
    (i : K G v x l c) (a b : V) : Int :=
  unitOf (P.dualHit σ i a) + unitOf (P.dualHit σ i b)

theorem Setup.jumpSix_forward (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (go : P.out σ i ≠ σ i) (ab : P.collar i a b)
    (p : stamp (P.history σ a) 0) (q : stamp (P.history σ b) 7) :
    P.jumpSix σ i a b + P.gateLoad σ i a b ≤ 1 ∧
    -P.jumpSix σ i a b + P.gateLoad σ i a b ≤ 1 := by
  have ba := P.collar_symm ab
  have m := P.across_step hs go ab p q
  have off : ¬ P.dualHit σ i a := fun t => ((P.opening hs ab).1.mp t.1).1 p
  have shared (t : P.dualHit σ i b) :
      ¬ stamp (P.history σ b) 1 ∧ (stamp (P.history σ b) 3 → stamp (P.history σ a) 4) := by
    refine ⟨((P.opening hs ba).1.mp t.1).2,fun b3 => ?_⟩
    have abc : mask (P.half σ) a = (f B).1 :=
      byContradiction fun h => P.forbid_flip hs ht ba ((P.opening hs ba).2 t.1)
        ((P.opening ht ba).2 t.2) p ((P.mid_bit hs ba).mp (.inl b3)) h
    exact ((P.mid_bit hs ab).mpr abc).resolve_left (fun a3 => m.pair.1 3 a3 b3)
  have r := level_limit m off shared
  have b0 := m.off0
  unfold Setup.jumpSix Setup.gateLoad Setup.flow Setup.moveEvent
  simp only [b0,p, false_and,true_and,show unitOf False = 0 by simp [unitOf]]
  omega

theorem Setup.jumpSix_bound (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (go : P.out σ i ≠ σ i)
    (surface : Surface (cut G v).edge x fs) (op : P.opposed fs σ i)
    (m : (a,b) ∈ fs.flatMap (P.collarAt i)) :
    P.jumpSix σ i a b + P.gateLoad σ i a b ≤ 1 ∧
    -P.jumpSix σ i a b + P.gateLoad σ i a b ≤ 1 := by
  have ab := P.mem_collar surface m
  have ba := P.collar_symm ab
  have u := P.collar_avoid hs ab
  have w := P.collar_avoid hs ba
  by_cases p : stamp (P.history σ a) 0
  · have q := (Ten.seven_edge (P.collar_pair hs ab) u w).resolve_left
      (fun k => op a b m (iff_of_true p k))
    exact P.jumpSix_forward hs ht go ab p q
  · have q := (Ten.zero_edge (P.collar_pair hs ab) u w).resolve_left p
    have r : stamp (P.history σ a) 7 := byContradiction fun k => op a b m (iff_of_false p k)
    have h := P.jumpSix_forward hs ht go ba q r
    unfold Setup.jumpSix Setup.gateLoad Setup.flow at h ⊢
    omega

/-- 计入重数。按对边起点数两份都命中的入口。 -/
noncomputable def Setup.dualCount (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) : Int :=
  lineSum (fun a _ => unitOf (P.dualHit σ i a)) (fs.flatMap (P.collarAt i))

theorem Setup.jumpSix_total (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (op : P.opposed fs σ i) :
    lineSum (P.jumpSix σ i) (fs.flatMap (P.collarAt i)) = 6 * (P.net fs σ i / 10) := by
  let f u := sixLevel (stamp (P.history σ u)) (P.dualHit σ i u)
  have split (L : List (Ten.Edge V)) :
      lineSum (P.jumpSix σ i) L =
        6 * lineSum (P.flow σ) L + lineSum (fun a b => f b - f a) L := by
    induction L with
    | nil => rfl
    | cons e L ih =>
      rw [line_cons,line_cons,line_cons,ih]
      unfold Setup.jumpSix f
      omega
  rw [split,P.collar_gradient hs surface i f,P.flow_net hs surface go op]
  omega

theorem Setup.gateLoad_total (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (i : K G v x l c) :
    lineSum (P.gateLoad σ i) (fs.flatMap (P.collarAt i)) = 2 * P.dualCount fs σ i := by
  let f u := unitOf (P.dualHit σ i u)
  have split (L : List (Ten.Edge V)) :
      lineSum (P.gateLoad σ i) L =
        2 * lineSum (fun a _ => f a) L + lineSum (fun a b => f b - f a) L := by
    induction L with
    | nil => rfl
    | cons e L ih =>
      rw [line_cons,line_cons,line_cons,ih]
      unfold Setup.gateLoad f
      omega
  rw [split,P.collar_gradient hs surface i f,Int.add_zero]
  rfl

theorem Setup.six_budget (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (op : P.opposed fs σ i) (nz : P.net fs σ i ≠ 0) :
    6 * (P.net fs σ i / 10).natAbs + 2 * P.dualCount fs σ i ≤
      ((fs.flatMap (P.collarAt i)).length : Int) := by
  have go : P.out σ i ≠ σ i := fun eq => nz (P.net_zero fs eq)
  have bound (L : List (Ten.Edge V)) (sub : L ⊆ fs.flatMap (P.collarAt i)) :
      lineSum (P.jumpSix σ i) L + lineSum (P.gateLoad σ i) L ≤ (L.length : Int) ∧
      -lineSum (P.jumpSix σ i) L + lineSum (P.gateLoad σ i) L ≤ (L.length : Int) := by
    induction L with
    | nil => exact ⟨Int.le_refl _,Int.le_refl _⟩
    | cons e L ih =>
      have h := P.jumpSix_bound hs ht go surface op (a := e.1) (b := e.2) (sub List.mem_cons_self)
      have rest := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      rw [line_cons,line_cons,List.length_cons]
      omega
  have r := bound _ (fun _ m => m)
  rw [P.jumpSix_total hs surface go op,P.gateLoad_total hs surface] at r
  omega

theorem unit_nonneg (p : Prop) : 0 ≤ unitOf p := by
  unfold unitOf
  split <;> decide

theorem Setup.flag_site (P : Setup G v x l f c) (B : V → Prop) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs)
    (gate : P.gateAt fs i a b) (hit : B a) :
    ∃ z, (a,z) ∈ fs.flatMap (P.collarAt i) := by
  rcases gate with m|m
  · exact ⟨_,m⟩
  apply byContradiction
  intro no
  let f (u : V) := unitOf (u = a ∧ B u)
  have lower (L : List (Ten.Edge V)) (sub : L ⊆ fs.flatMap (P.collarAt i)) :
      0 ≤ lineSum (fun u v => f v - f u) L ∧
      ((b,a) ∈ L → 0 < lineSum (fun u v => f v - f u) L) := by
    induction L with
    | nil => simp [lineSum]
    | cons e L ih =>
      have rest := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      have off : e.1 ≠ a := fun eq => no ⟨e.2,eq ▸ sub List.mem_cons_self⟩
      have zero : f e.1 = 0 := by simp [f,unitOf,off]
      have nn : 0 ≤ f e.2 := unit_nonneg _
      rw [line_cons,zero]
      refine ⟨by omega,fun mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl|t
      · have k : f a = 1 := by simp [f,unitOf,hit]
        change 0 < f a - 0 + _
        omega
      · have := rest.2 t
        omega
  have h := (lower _ (fun _ m => m)).2 m
  rw [P.collar_gradient hs surface i f] at h
  omega

theorem Setup.flagCount_one (P : Setup G v x l f c) (B : V → Prop) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs)
    (gate : P.gateAt fs i a b) (hit : B a) :
    1 ≤ lineSum (fun u _ => unitOf (B u)) (fs.flatMap (P.collarAt i)) ∧
    (lineSum (fun u _ => unitOf (B u)) (fs.flatMap (P.collarAt i)) = 1 → ∀ u z, P.gateAt fs i u z → B u → u = a) := by
  let f := fun u (_ : V) => unitOf (B u)
  have lower (L : List (Ten.Edge V)) :
      0 ≤ lineSum f L ∧
      (∀ u z, (u,z) ∈ L → B u → 1 ≤ lineSum f L) ∧
      (∀ u z w y, (u,z) ∈ L → B u → (w,y) ∈ L → B w →
        u ≠ w → 2 ≤ lineSum f L) := by
    induction L with
    | nil => simp [lineSum]
    | cons e L ih =>
      rw [line_cons]
      have nn : 0 ≤ f e.1 e.2 := unit_nonneg _
      refine ⟨by omega,?_,?_⟩
      · intro u z m h
        rcases List.mem_cons.mp m with rfl|t
        · have k : f u z = 1 := by simp [f,unitOf,h]
          change 1 ≤ f u z + _
          omega
        · have := ih.2.1 _ _ t h
          omega
      · intro u z w y m h n k ne
        rcases List.mem_cons.mp m with rfl|t
        · have wL := (List.mem_cons.mp n).resolve_left (fun e => ne (congrArg Prod.fst e.symm))
          have := ih.2.1 _ _ wL k
          have ok : f u z = 1 := by simp [f,unitOf,h]
          change 2 ≤ f u z + _
          omega
        rcases List.mem_cons.mp n with rfl|r
        · have := ih.2.1 _ _ t h
          have ok : f w y = 1 := by simp [f,unitOf,k]
          change 2 ≤ f w y + _
          omega
        · have := ih.2.2 _ _ _ _ t h r k ne
          omega
  obtain ⟨z,m⟩ := P.flag_site B hs surface gate hit
  refine ⟨(lower _).2.1 _ _ m hit,fun one u w edge dual => ?_⟩
  apply byContradiction
  intro ne
  obtain ⟨y,n⟩ := P.flag_site B hs surface edge dual
  have h : 2 ≤ lineSum (fun u _ => unitOf (B u)) (fs.flatMap (P.collarAt i)) := (lower _).2.2 _ _ _ _ n dual m hit ne
  omega

theorem Setup.dual_site (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs)
    (gate : P.gateAt fs i a b) (hit : P.dualHit σ i a) :
    ∃ z, (a,z) ∈ fs.flatMap (P.collarAt i) := by
  exact P.flag_site (P.dualHit σ i) hs surface gate hit

theorem Setup.dualCount_one (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs)
    (gate : P.gateAt fs i a b) (hit : P.dualHit σ i a) :
    1 ≤ P.dualCount fs σ i ∧
    (P.dualCount fs σ i = 1 → ∀ u z, P.gateAt fs i u z → P.dualHit σ i u → u = a) := by
  exact P.flagCount_one (P.dualHit σ i) hs surface gate hit

theorem Setup.dual_minimum (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (op : P.opposed fs σ i)
    (nz : P.net fs σ i ≠ 0) : 1 ≤ P.dualCount fs σ i := by
  obtain ⟨_,_,_,_,_,_,_,_,gate,_,path,_⟩ := P.flow_bypass hs ht surface links op nz
  exact (P.dualCount_one hs surface gate (P.prefix_hits path)).1

/-- 八项表非零时，恰有一个两份实现都能命中的入口，且在出边表中只出现一次。 -/
theorem Setup.oct_single (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (op : P.opposed fs σ i)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8) :
    (fs.flatMap (P.collarAt i)).length = 8 ∧
    (P.net fs σ i = 10 ∨ P.net fs σ i = -10) ∧ P.dualCount fs σ i = 1 ∧
    ∃ a b, P.gateAt fs i a b ∧ P.sharedPrefix σ i a ∧
      ∀ u z, P.gateAt fs i u z → P.dualHit σ i u → u = a := by
  obtain ⟨_,_,a,b,_,_,_,_,gate,_,path,_⟩ := P.flow_bypass hs ht surface links op nz
  obtain ⟨lo,uniq⟩ := P.dualCount_one hs surface gate (P.prefix_hits path)
  have div := P.net_ten hs surface i
  have h := P.six_budget hs ht surface op nz
  exact ⟨by omega,by omega,by omega,a,b,gate,path,uniq (by omega)⟩

end Xinghan.Joint
