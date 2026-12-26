import TenBarrier

/-!
# 任意非零整数内项都强迫长圈，缺一级就精确消失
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
open Xinghan.Flux (Surface Integrates)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.Ten (stamp Time Clock Avoid)
variable {u z w y g h : V}

variable {R S : V → V → Prop} {es : List (V × V)}

theorem Travel.enlarge (t : Travel R a b es) (h : ∀ u z, R u z → S u z) :
    Travel S a b es := by
  induction t with
  | here => exact .here _
  | next e _ ih => exact .next (h _ _ e) ih

theorem Travel.starts (t : Travel R a b es) {Q : V → Prop} (h : ∀ u z, R u z → Q u) :
    ∀ u ∈ es.map Prod.fst, Q u := by
  induction t with
  | here => simp
  | next e _ ih =>
    intro u m
    rcases List.mem_cons.mp m with eq|m
    · exact eq.symm ▸ h _ _ e
    · exact ih u m

theorem Setup.inner_exact (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (p : Bool)
    (grad : Integrates (P.innerStep fs σ i) (P.debt σ p)) :
    P.innerSum fs σ i p = 0 := by
  obtain ⟨ψ,good⟩ := grad
  have one (u y z : V) (m : CyclicFace fs u y z) :
      P.inward i (P.charge σ p) u y z = P.inward i (P.fit fs σ i p ψ) u y z := by
    unfold Setup.inward
    split
    next h =>
      unfold Setup.charge Setup.fit
      split
      · rfl
      next k =>
        split
        next w => exact good y z ⟨h.2.1,h.2.2,w,u,k,h.1,.inl m⟩
        next => omega
    next => rfl
  unfold Setup.innerSum
  rw [← P.fit_zero hs surface i p ψ]
  congr 1
  apply List.map_congr_left
  rintro ⟨a,b,d⟩ m
  simp only [Setup.faceLoss,one a b d (.inl m),one b d a (.inr (.inr m)),
    one d a b (.inr (.inl m))]

def Setup.innerRoad (P : Setup G v x l f c) (i : K G v x l c) (y z : V) :=
  P.owner y = some i ∧ P.owner z = some i ∧ (cut G v).edge y z

def Setup.noLong (P : Setup G v x l f c) (i : K G v x l c) :=
  ∀ a es, Travel (P.innerRoad i) a a es → (es.map Prod.fst).Nodup → es.length < 10

def Setup.missingLevel (P : Setup G v x l f c) (σ : Bits G v x l c) (i : K G v x l c) :=
  ∃ k : Int, ∀ y, P.owner y = some i → (P.coilLevel σ y - k) % 10 ≠ 0

def Setup.longCoil (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) :=
  ∃ a es, Travel (P.innerStep fs σ i) a a es ∧ (es.map Prod.fst).Nodup ∧
    0 < lineSum (P.debt σ true) es ∧ 10 ≤ es.length ∧
    ∀ k : Int, ∃ u ∈ es.map Prod.fst, (P.coilLevel σ u - k) % 10 = 0

theorem Setup.nonzero_coil (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (nz : P.innerSum fs σ i true ≠ 0) : P.longCoil fs σ i := by
  have hot : ∃ a es, Travel (P.innerStep fs σ i) a a es ∧ 0 < lineSum (P.debt σ true) es := by
    apply byContradiction
    intro no
    apply nz
    apply P.inner_exact hs surface
    apply (potential_iff (fun _ _ => P.step_back) (P.debt_skew σ true)).mpr
    intro a es t
    obtain ⟨ts,r,eq⟩ := t.reverse (fun _ _ => P.step_back) (P.debt_skew σ true)
    have f : ¬ 0 < lineSum (P.debt σ true) es := fun h => no ⟨_,_,t,h⟩
    have b : ¬ 0 < lineSum (P.debt σ true) ts := fun h => no ⟨_,_,r,h⟩
    omega
  obtain ⟨_,_,t,h⟩ := hot
  obtain ⟨a,es,r,nd,pos⟩ := t.positive_simple h
  have jump := fun y z => P.inner_tick hs surface go (y := y) (z := z)
  have bound := r.tick_bound (P.coilLevel σ) jump
  have size : 10 ≤ es.length := by omega
  refine ⟨a,es,r,nd,pos,size,?_⟩
  intro k
  apply byContradiction
  intro no
  have absent := fun u (m : u ∈ es.map Prod.fst) h => no ⟨u,m,h⟩
  have start : a ∈ es.map Prod.fst := by
    cases r with
    | here => contradiction
    | next => simp
  have flat := r.tick_flat (P.coilLevel σ) jump k absent (absent _ start)
  omega

theorem Setup.inner_vanish (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i)
    (light : P.noLong i ∨ P.missingLevel σ i) :
    P.innerSum fs σ i true = 0 := by
  apply byContradiction
  intro nz
  obtain ⟨a,es,t,nd,_,size,all⟩ := P.nonzero_coil hs surface go nz
  rcases light with short|⟨k,h⟩
  · have lift : Travel (P.innerRoad i) a a es := t.enlarge (by
      intro y z e
      obtain ⟨u,_,_,_,edge,_⟩ := P.inner_triangle surface e
      exact ⟨e.1,e.2.1,edge⟩)
    exact Nat.not_lt.mpr size (short a es lift nd)
  · obtain ⟨u,m,eq⟩ := all k
    exact h u (t.starts (Q := fun y => P.owner y = some i) (fun _ _ e => e.1) u m) eq

end Xinghan.Joint
