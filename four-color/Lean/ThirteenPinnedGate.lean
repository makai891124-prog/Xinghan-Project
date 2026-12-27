import ThirteenLocalResult
import ThirteenStrict

/-!
# 钉在边界的 AD 分量也可以分离

若第三点属于通向 p 的 AD 分量，任何通向内部的 AC 路都要有一次
从该 AD 分量进入本位的接触。无须另造一份改变钉点颜色的起点。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Link Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface Integrates)
open Xinghan.Ten (stamp Time Edge)
open Xinghan.ReturnOrder (Frozen)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}

noncomputable def Setup.gateCross (P : Setup G v x l f c) (i : K G v x l c) (u : V)
    (a b : V) : Int :=
  unitOf (P.owner a = some i ∧ Reach (cut G v).edge c u b) -
  unitOf (P.owner b = some i ∧ Reach (cut G v).edge c u a)

theorem Setup.gateCross_closed (P : Setup G v x l f c) (ad : mask c u ≠ (f B).1)
    (i : K G v x l c)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    P.gateCross i u a b + P.gateCross i u b d + P.gateCross i u d a = 0 := by
  let L (z : V) := P.owner z = some i
  let R (z : V) := Reach (cut G v).edge c u z
  have away (z) (h : R z) : mask c z ≠ (f B).1 := fun q => ad ((mask_along h).trans q)
  have excl (z) (e : L z) : ¬ R z := fun h => away _ h (P.owner_tag e).1
  have uniform {x y z} (xy : (cut G v).edge x y) (yz : (cut G v).edge y z)
      (zx : (cut G v).edge z x) (xx : L x) (yy : R y) : L z ∨ R z := by
    by_cases k : mask c z = (f B).1
    · exact .inl (P.owners_along xx ((cut G v).symm zx) k)
    have e := (Bool.eq_not_of_ne (away _ yy)).trans (Bool.eq_not_of_ne k).symm
    exact .inr (yy.step (.inl ⟨yz,e⟩) trivial)
  have h₁ := uniform ab bd da
  have h₂ := uniform bd da ab
  have h₃ := uniform da ab bd
  have k₁ := uniform ((cut G v).symm ab) ((cut G v).symm da) ((cut G v).symm bd)
  have k₂ := uniform ((cut G v).symm bd) ((cut G v).symm ab) ((cut G v).symm da)
  have k₃ := uniform ((cut G v).symm da) ((cut G v).symm bd) ((cut G v).symm ab)
  have xa := excl a
  have xb := excl b
  have xd := excl d
  change unitOf (L a ∧ R b) - unitOf (L b ∧ R a) +
    (unitOf (L b ∧ R d) - unitOf (L d ∧ R b)) +
    (unitOf (L d ∧ R a) - unitOf (L a ∧ R d)) = 0
  unfold unitOf
  grind only

theorem Setup.pinned_off (P : Setup G v x l f c) (hs : P.live σ)
    (ad : mask c u ≠ (f B).1) (m : u ∈ l)
    (pin : tag (cut G v).edge (lanePin x l) c u = none)
    (off : ¬ P.alignedAt σ u) : Reach (cut G v).edge c u (x p) := by
  have free : ¬ Free (cut G v).edge (lanePin x l) c u := by
    intro h
    simp [tag,h] at pin
  unfold Free at free
  obtain ⟨d,h⟩ := not_forall.mp free
  obtain ⟨path,pinned⟩ := Classical.not_imp.mp h
  have mem : d ∈ l := by
    induction path with
    | start => exact m
    | step _ e _ _ =>
      exact e.elim (fun a => (P.finite.2 _ _ a.1).2) (fun a => (P.finite.2 _ _ a.1).1)
  obtain ⟨j,rfl⟩ := (not_not.mp pinned).resolve_left (not_not.mpr mem)
  have outside : mask c (x j) ≠ (f B).1 := fun e => ad ((mask_along path).trans e)
  cases j with
  | p => exact path
  | q => exact (outside (congrArg Prod.fst (P.chart.read q))).elim
  | s => exact (outside ((congrArg Prod.fst (P.chart.read s)).trans P.pair.symm)).elim
  | r =>
    have old : P.rSide u := Reduction.reverse_walk (P.pass_reach (.inl ad) path)
    exact (off ((P.side_locked hs ad m pin).mpr old)).elim
  | t =>
    have ap : mask c (x p) ≠ (f B).1 := by
      intro e
      have n := (congrArg Prod.fst (P.chart.read p)).symm.trans e
      rcases Fixed.two_in_one_bit (f B) (f C) (f A) (fun e => nomatch P.chart.separate e)
        P.pair n with e|e <;> exact nomatch P.chart.separate e
    have eq := (Bool.eq_not_of_ne outside).trans (Bool.eq_not_of_ne ap).symm
    exact path.step (.inl ⟨P.wheel.edge t,eq⟩) trivial

theorem Setup.cross_constant (P : Setup G v x l f c)
    (ad : mask c u ≠ (f B).1) {φ : V → Int}
    (eq : ∀ b d, (cut G v).edge b d → P.gateCross i u b d = φ d - φ b)
    (way : Reach (cut G v).edge c u a) : φ a = φ u := by
  have out {b} (t : Reach (cut G v).edge c u b) : P.owner b ≠ some i :=
    fun h => ad ((mask_along t).trans (P.owner_tag h).1)
  induction way with
  | start => rfl
  | @step b d path e _ ih =>
    have h := eq b d (e.elim (fun g => g.1) (fun g => (cut G v).symm g.1))
    simp [Setup.gateCross,out path,out (path.step e trivial),unitOf] at h
    omega

theorem Setup.pinned_contact (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (ad : mask c u ≠ (f B).1) (off : ¬ P.alignedAt σ u)
    (pin : tag (cut G v).edge (lanePin x l) c u = none)
    (d : P.start σ u = f D) (uy : (cut G v).edge u y) (my : P.owner y = some i)
    (path : Link (cut G v).edge (P.start σ) (f A) (f C) (x p) y)
    (grad : Integrates (cut G v).edge (P.gateCross i u)) : P.hasPort fs σ i := by
  obtain ⟨φ,eq⟩ := grad
  have const := fun {a} => P.cross_constant (a := a) ad eq
  have out : P.owner u ≠ some i := fun h => ad (P.owner_tag h).1
  have bound : φ y ≠ φ u := by
    have h := eq u y uy
    simp [Setup.gateCross,out,my,here,unitOf] at h
    omega
  have home := P.pinned_off hs ad (P.finite.2 _ _ uy).1 pin off
  clear my uy
  induction path with
  | start => exact (bound (const home)).elim
  | @step a b left step ac ih =>
    by_cases same : φ a = φ u
    · have edge := Reduction.undirect step
      have h := eq a b edge
      have ne : a ≠ u := by
        rintro rfl
        rcases left.ends with h|h <;> exact nomatch P.chart.separate (d.symm.trans h)
      have tagb : ¬ Reach (cut G v).edge c u b := mt const bound
      have key : P.owner b = some i ∧ Reach (cut G v).edge c u a := by
        apply byContradiction
        intro nk
        simp [Setup.gateCross,tagb,unitOf,nk] at h
        omega
      have aa : mask c a ≠ (f B).1 := fun k => ad ((mask_along key.2).trans k)
      have anti : ¬ P.alignedAt σ a := fun k =>
        off (P.ad_sync hs aa k (Reduction.reverse_walk key.2))
      have next : P.outNeighbor i a := by
        have way := key.2
        clear left step key same h edge aa anti
        cases way with
        | start => exact (ne rfl).elim
        | @step b _ way e _ =>
          have h := mask_along way
          exact ⟨b,e.elim (fun g => (cut G v).symm g.1) (fun g => g.1),
            fun k => ad (h.trans (P.owner_tag k).1)⟩
      obtain ⟨w,g⟩ := P.contact_gate surface links (fun k => aa (P.owner_tag k).1) next key.1 edge
      exact ⟨a,w,g,P.a_port hs aa anti left⟩
    exact ih same

end Xinghan.Joint
