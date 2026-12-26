import TenDivide

/-!
# 六级环流在每一级的下界

在目标层 k 两侧取值 0 和 2，层上取 1。该势差加二倍有向事件，
绝对值至多为两端命中该层的次数。沿对边表求和时势差严格抵消。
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
  {fs : List (Ten.Face V)} {u z w y : V}

noncomputable def Setup.heightSix (P : Setup G v x l f c) (σ : Bits G v x l c)
    (i : K G v x l c) (u : V) : Int :=
  sixLevel (stamp (P.history σ u)) (P.dualHit σ i u)

theorem Setup.height_range (P : Setup G v x l f c) (σ : Bits G v x l c)
    (i : K G v x l c) (u : V) : 0 ≤ P.heightSix σ i u ∧ P.heightSix σ i u ≤ 5 := by
  unfold Setup.heightSix sixLevel
  grind only

def sixCutHeight (k n : Int) := if n < k then (0 : Int) else if n = k then 1 else 2

theorem sixCutHeight_bound (k a b r : Int) (k0 : 0 ≤ k) (k5 : k ≤ 5)
    (s : 0 ≤ a ∧ a ≤ 5) (t : 0 ≤ b ∧ b ≤ 5)
    (h : -1 ≤ 6*r+b-a ∧ 6*r+b-a ≤ 1) :
    let j := 2*r + sixCutHeight k b - sixCutHeight k a
    let n := unitOf (a = k) + unitOf (b = k)
    j ≤ n ∧ -j ≤ n := by
  simp only [sixCutHeight,unitOf]
  grind only

noncomputable def Setup.levelCount (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) (k : Int) : Int :=
  lineSum (fun u _ => unitOf (P.heightSix σ i u = k)) (fs.flatMap (P.collarAt i))

theorem Setup.level_lower (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (op : P.opposed fs σ i) (nz : P.net fs σ i ≠ 0)
    (k : Int) (k0 : 0 ≤ k) (k5 : k ≤ 5) :
    ((P.net fs σ i / 10).natAbs : Int) ≤ P.levelCount fs σ i k := by
  have go : P.out σ i ≠ σ i := fun eq => nz (P.net_zero fs eq)
  let ψ u := sixCutHeight k (P.heightSix σ i u)
  let H u := unitOf (P.heightSix σ i u = k)
  have bound (L : List (Ten.Edge V)) (sub : L ⊆ fs.flatMap (P.collarAt i)) :
      let j := 2 * lineSum (P.flow σ) L + lineSum (fun u w => ψ w - ψ u) L
      let n := 2 * lineSum (fun u _ => H u) L + lineSum (fun u w => H w - H u) L
      j ≤ n ∧ -j ≤ n := by
    induction L with
    | nil => exact ⟨Int.le_refl _,Int.le_refl _⟩
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      have m : (a,b) ∈ fs.flatMap (P.collarAt i) := sub List.mem_cons_self
      have j := P.jumpSix_bound hs ht go surface op m
      have pa := unit_nonneg (P.dualHit σ i a)
      have pb := unit_nonneg (P.dualHit σ i b)
      unfold Setup.gateLoad at j
      have step := sixCutHeight_bound k _ _ (P.flow σ a b) k0 k5
        (P.height_range σ i a) (P.height_range σ i b) (by
          change -1 ≤ P.jumpSix σ i a b ∧ P.jumpSix σ i a b ≤ 1
          omega)
      have tail := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      simp only [line_cons,H,ψ] at tail ⊢
      omega
  have h := bound _ (fun _ m => m)
  rw [P.collar_gradient hs surface i ψ,P.collar_gradient hs surface i H] at h
  rw [P.flow_net hs surface go op]
  unfold Setup.levelCount
  unfold H at h
  omega


theorem Setup.missed_levels (P : Setup G v x l f c) (hs : P.live σ) (ab : P.collar i u z) :
    (P.heightSix σ i u = 1 ↔ stamp (P.history σ u) 1 ∧ stamp (P.history σ u) 4) ∧
    (P.heightSix σ i u = 3 ↔ stamp (P.history σ u) 1 ∧ ¬ stamp (P.history σ u) 4) ∧
    unitOf (P.heightSix σ i u = 1) + unitOf (P.heightSix σ i u = 3) +
      unitOf (runHit G v x f (P.start σ) 0 u) = unitOf (¬ stamp (P.history σ u) 0) := by
  have q := (P.opening hs ab).1
  have s := (P.collar_clock hs ab).sparse 0
  have t := (P.collar_clock hs ab).sparse 1
  simp only [Setup.heightSix,sixLevel,unitOf]
  grind only

theorem Setup.missed_total (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (i : K G v x l c) :
    2 * (P.levelCount fs σ i 1 + P.levelCount fs σ i 3 + P.oldCount fs σ i) =
      ((fs.flatMap (P.collarAt i)).length : Int) := by
  let ψ a := unitOf (¬ stamp (P.history σ a) 0)
  have eq (L : List (Ten.Edge V)) (sub : L ⊆ fs.flatMap (P.collarAt i)) :
      2 * (lineSum (fun u _ => unitOf (P.heightSix σ i u = 1)) L +
        lineSum (fun u _ => unitOf (P.heightSix σ i u = 3)) L +
        lineSum (fun u _ => unitOf (runHit G v x f (P.start σ) 0 u)) L) +
        lineSum (fun a b => ψ b - ψ a) L = (L.length : Int) := by
    induction L with
    | nil => rfl
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      have m : (a,b) ∈ fs.flatMap (P.collarAt i) := sub List.mem_cons_self
      have ab := P.mem_collar surface m
      have one := (P.missed_levels hs ab).2.2
      have xy : ψ a + ψ b = 1 := by
        have p := P.collar_pair hs ab
        have sep := p.1 0
        have at0 := Ten.zero_edge p (P.collar_avoid hs ab) (P.collar_avoid hs (P.collar_symm ab))
        unfold ψ unitOf
        grind only
      have tail := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      simp only [line_cons,List.length_cons]
      change _ = ψ a at one
      omega
  have h := eq _ (fun _ m => m)
  rw [P.collar_gradient hs surface i ψ,Int.add_zero] at h
  exact h

theorem Setup.two_missed (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (op : P.opposed fs σ i)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8) :
    P.levelCount fs σ i 1 = 1 ∧ P.levelCount fs σ i 3 = 1 := by
  have m := P.missed_total hs surface i
  have a := P.level_lower hs ht surface op nz 1 (by decide) (by decide)
  have b := P.level_lower hs ht surface op nz 3 (by decide) (by decide)
  have t := (P.oct_pair hs ht surface links op nz small).1
  have k := P.net_ten hs surface i
  omega

theorem Setup.level_at (P : Setup G v x l f c) {k : Int} (one : P.levelCount fs σ i k = 1) :
    ∃ u z, P.gateAt fs i u z ∧ P.heightSix σ i u = k := by
  apply byContradiction
  intro no
  have h : P.levelCount fs σ i k = 0 := by
    apply SignCube.sum_zero
    rintro ⟨a,b⟩ m
    exact ite_eq_right (fun e => no ⟨a,b,.inl m,e⟩)
  omega

theorem Setup.level_unique (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs)
    {k : Int} (one : P.levelCount fs σ i k = 1)
    (gate : P.gateAt fs i u z) (hit : P.heightSix σ i u = k) :
    ∀ a b, P.gateAt fs i a b → P.heightSix σ i a = k → a = u :=
  (P.flagCount_one (fun a => P.heightSix σ i a = k) hs surface gate hit).2 one


/-- 任意非零全异侧表，六级中连续两级之间都发生了真实相邻。 -/
theorem Setup.six_neighbors (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (op : P.opposed fs σ i) (nz : P.net fs σ i ≠ 0)
    (k : Int) (k0 : 0 ≤ k) (k5 : k < 5) :
    ∃ a b, P.gateAt fs i a b ∧ P.heightSix σ i a = k ∧ P.heightSix σ i b = k + 1 := by
  have go : P.out σ i ≠ σ i := fun eq => nz (P.net_zero fs eq)
  let ψ u := unitOf (P.heightSix σ i u ≤ k)
  apply byContradiction
  intro no
  apply nz
  rw [P.flow_net hs surface go op]
  have eq : lineSum (P.flow σ) (fs.flatMap (P.collarAt i)) =
      lineSum (fun a b => ψ b - ψ a) (fs.flatMap (P.collarAt i)) := by
    unfold lineSum
    congr 1
    apply List.map_congr_left
    rintro ⟨a,b⟩ m
    have j := P.jumpSix_bound hs ht go surface op m
    have pa := unit_nonneg (P.dualHit σ i a)
    have pb := unit_nonneg (P.dualHit σ i b)
    have ra := P.height_range σ i a
    have rb := P.height_range σ i b
    have off : ¬(P.heightSix σ i a = k ∧ P.heightSix σ i b = k + 1) :=
      fun h => no ⟨a,b,.inl m,h⟩
    have back : ¬(P.heightSix σ i b = k ∧ P.heightSix σ i a = k + 1) :=
      fun h => no ⟨b,a,.inr m,h⟩
    have h : -1 ≤ 6 * P.flow σ a b + P.heightSix σ i b - P.heightSix σ i a ∧
        6 * P.flow σ a b + P.heightSix σ i b - P.heightSix σ i a ≤ 1 := by
      unfold Setup.gateLoad at j
      change -1 ≤ P.jumpSix σ i a b ∧ P.jumpSix σ i a b ≤ 1
      omega
    change P.flow σ a b = ψ b - ψ a
    unfold ψ unitOf
    split <;> split <;> omega
  rw [eq,P.collar_gradient hs surface i ψ,Int.mul_zero]

theorem Setup.six_saturation (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (op : P.opposed fs σ i) (nz : P.net fs σ i ≠ 0)
    (tight : 6 * (P.net fs σ i / 10).natAbs + 2 * P.dualCount fs σ i =
      ((fs.flatMap (P.collarAt i)).length : Int))
    (m : (u,z) ∈ fs.flatMap (P.collarAt i)) :
    (0 < P.net fs σ i ∧ P.jumpSix σ i u z + P.gateLoad σ i u z = 1) ∨
    (P.net fs σ i < 0 ∧ -P.jumpSix σ i u z + P.gateLoad σ i u z = 1) := by
  have go : P.out σ i ≠ σ i := fun eq => nz (P.net_zero fs eq)
  have bound (L : List (Ten.Edge V)) (sub : L ⊆ fs.flatMap (P.collarAt i)) :
      let a := lineSum (P.jumpSix σ i) L
      let b := lineSum (P.gateLoad σ i) L
      a + b ≤ (L.length : Int) ∧ -a + b ≤ (L.length : Int) ∧
      ((u,z) ∈ L → (a+b = (L.length : Int) → P.jumpSix σ i u z + P.gateLoad σ i u z = 1) ∧
        (-a+b = (L.length : Int) → -P.jumpSix σ i u z + P.gateLoad σ i u z = 1)) := by
    induction L with
    | nil => exact ⟨Int.le_refl _,Int.le_refl _,fun h => by cases h⟩
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      have h := P.jumpSix_bound hs ht go surface op (a := a) (b := b) (sub List.mem_cons_self)
      have rest := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      simp only [line_cons,List.length_cons]
      refine ⟨by omega,by omega,fun mem => ?_⟩
      rcases List.mem_cons.mp mem with e|tail
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        omega
      have r := rest.2.2 tail
      omega
  have h := (bound _ (fun _ m => m)).2.2 m
  rw [P.jumpSix_total hs surface go op,P.gateLoad_total hs surface] at h
  have n := P.net_ten hs surface i
  omega

end Xinghan.Joint
