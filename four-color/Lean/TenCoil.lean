import TenOdd

/-!
# 奇数内项强迫一条遍历十级的真实内圈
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
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.Ten (stamp Time Clock Avoid)
variable {u z w y g h : V}

theorem Setup.inner_triangle (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (step : P.innerStep fs σ i y z) :
    ∃ u, ¬ P.alignedAt σ u ∧ P.owner u ≠ some i ∧
      (cut G v).edge u y ∧ (cut G v).edge y z ∧ (cut G v).edge z u := by
  obtain ⟨_,_,_,u,k,r,h⟩ := step
  have edge {a b d} (face : CyclicFace fs a b d) :
      (cut G v).edge a b ∧ (cut G v).edge b d ∧ (cut G v).edge d a := by
    rcases face with m|m|m
    · exact surface.1 _ m
    · obtain ⟨s,t,v⟩ := surface.1 _ m; exact ⟨v,s,t⟩
    · obtain ⟨s,t,v⟩ := surface.1 _ m; exact ⟨t,v,s⟩
  refine ⟨u,k,r,?_⟩
  rcases h with m|m
  · exact edge m
  · obtain ⟨a,b,d⟩ := edge m
    exact ⟨(cut G v).symm d,(cut G v).symm b,(cut G v).symm a⟩

noncomputable def Setup.coilLevel (P : Setup G v x l f c) (σ : Bits G v x l c) (y : V) :=
  innerLevel (P.history σ y)

theorem Setup.inner_tick (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (step : P.innerStep fs σ i y z) :
    let r := 10 * P.debt σ true y z + P.coilLevel σ z - P.coilLevel σ y
    r = -1 ∨ r = 1 := by
  obtain ⟨u,same,out,uy,yz,zu⟩ := P.inner_triangle surface step
  have my := step.1
  have mz := step.2.1
  obtain ⟨mu,mem⟩ := P.finite.2 _ _ uy
  have nm := (P.finite.2 _ _ zu).1
  have ad : mask c u ≠ (f B).1 := fun eq => out (P.owners_along my ((cut G v).symm uy) eq)
  obtain ⟨cu,au⟩ := P.ad_clock hs ad mu
  have oy := P.open_time hs mem
  have oz := P.open_time hs nm
  have n := P.time_ne hs yz
  have rp := P.time_ne hs uy
  have q := P.time_ne hs ((cut G v).symm zu)
  rcases P.seam_ends hs my go mem with ⟨by',ey⟩|⟨cy,ey⟩ <;>
    rcases P.seam_ends hs mz go nm with ⟨bz,ez⟩|⟨cz,ez⟩
  · exact (n 0 (by'.trans bz.symm)).elim
  · have eq := level_balance cu au same oy oz rp q n by' ey cz ez
    simpa [Setup.debt,Setup.coilLevel,by',cz] using eq
  · have eq := level_balance cu au same oz oy q rp (fun t => Ne.symm (n t)) bz ez cy ey
    simp only [Setup.debt,Setup.coilLevel,cy,bz,reduceCtorEq,ite_true,ite_false,
      true_and,false_and,Int.zero_sub] at eq ⊢
    omega
  · exact (n 0 (cy.trans cz.symm)).elim

variable {R : V → V → Prop} {W : V → V → Int} {es : List (V × V)}

theorem Travel.tick_bound (t : Travel R a b es) (φ : V → Int)
    (jump : ∀ y z, R y z → let r := 10 * W y z + φ z - φ y; r = -1 ∨ r = 1) :
    let d := 10 * lineSum W es + φ b - φ a;
    -(es.length : Int) ≤ d ∧ d ≤ es.length := by
  induction t with
  | here => simp [lineSum]
  | next e _ ih =>
    have := jump _ _ e
    rw [line_cons,List.length_cons]
    omega

theorem Travel.tick_flat (t : Travel R a b es) (φ : V → Int)
    (jump : ∀ y z, R y z → let r := 10 * W y z + φ z - φ y; r = -1 ∨ r = 1)
    (k : Int) (absent : ∀ u ∈ es.map Prod.fst, (φ u - k) % 10 ≠ 0)
    (last : (φ b - k) % 10 ≠ 0) :
    10 * lineSum W es + φ b - φ a = (φ b - k) % 10 - (φ a - k) % 10 := by
  induction t with
  | here => simp [lineSum]
  | @next a z b l e p ih =>
    have off := absent a (by simp)
    have rest : ∀ u ∈ l.map Prod.fst, (φ u - k) % 10 ≠ 0 :=
      fun u m => absent _ (List.mem_cons_of_mem _ m)
    have next : (φ z - k) % 10 ≠ 0 := by
      cases p with
      | here => exact last
      | next => exact rest _ (by simp)
    have := jump a z e
    have := ih rest last
    rw [line_cons]
    omega

theorem Setup.inner_ten_cycle (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (odd : ¬ 2 ∣ P.innerSum fs σ i true) :
    ∃ a es, Travel (P.innerStep fs σ i) a a es ∧ (es.map Prod.fst).Nodup ∧
      (¬ 2 ∣ lineSum (P.debt σ true) es) ∧ 10 ≤ es.length ∧
      ∀ k : Int, ∃ u ∈ es.map Prod.fst, (P.coilLevel σ u - k) % 10 = 0 := by
  obtain ⟨a,es,t,nd,h⟩ := P.odd_inner_loop hs surface odd
  have jump := fun y z => P.inner_tick hs surface go (y := y) (z := z)
  have bound := t.tick_bound (P.coilLevel σ) jump
  have size : 10 ≤ es.length := by omega
  refine ⟨a,es,t,nd,h,size,?_⟩
  intro k
  apply byContradiction
  intro no
  have absent := fun u (m : u ∈ es.map Prod.fst) h => no ⟨u,m,h⟩
  have start : a ∈ es.map Prod.fst := by
    cases t with
    | here => contradiction
    | next => simp
  have flat := t.tick_flat (P.coilLevel σ) jump k absent (absent _ start)
  omega

end Xinghan.Joint
