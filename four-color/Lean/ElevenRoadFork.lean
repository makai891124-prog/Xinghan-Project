import ElevenRoadCut

/-!
# 反证下割点两侧必须有不同的 D 门

把所有外部孤立点改为 A，缩小 BD 子图。若没有双重复用，新着色
仍有 BD 路。由两端分别走到割点前的最后一步，可得两个不同的 D 门。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two Link Walk)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit Good)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e u y z w : V}
  {P : Setup G v x l f c} {σ τ ρ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Ten.Face V)}


open Xinghan.Reduction (DoubleUse)

theorem Setup.pruned_bd (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (ρ : Bits G v x l c) (i : K G v x l c) :
    Walk (cut G v).edge (fun u => Two (P.start ρ) (f B) (f D) u ∧
      (P.owner u ≠ some i → P.outNeighbor i u)) (x q) (x t) := by
  let hide := fun u => u ∈ l ∧ P.owner u ≠ some i ∧ ¬ P.outNeighbor i u
  let r := fun u => if hide u then f A else P.start ρ u
  have ok := valid (pin := lanePin x l) P.proper ρ
  have rim (j) : P.outNeighbor i (x j) := ⟨_,P.wheel.edge j,P.rim_outside i _⟩
  have fix : Same (lanePin x l) c r := by
    intro u h
    have no : ¬ hide u := by
      rcases h with off|⟨j,rfl⟩
      · exact fun g => off g.1
      · exact fun g => g.2.2 (rim j)
    exact (ite_eq_right no).trans (ok.2.1 u h)
  have clear {u z} (hu : hide u) (e : (cut G v).edge u z) : r u ≠ r z := by
    have own : P.owner z = some i := byContradiction fun out => hu.2.2 ⟨z,e,out⟩
    have no : ¬ hide z := fun h => h.2.1 own
    unfold r
    rw [ite_eq_left hu,ite_eq_right no]
    intro eq
    rcases P.start_inside own ρ with k|k <;> exact nomatch P.chart.separate (eq.trans k)
  have good : Good G v r := by
    intro u z e
    by_cases a : hide u
    · exact clear a e
    by_cases b : hide z
    · exact Ne.symm (clear b ((cut G v).symm e))
    unfold r
    rw [ite_eq_right a,ite_eq_right b]
    exact ok.1 _ _ e
  have ch := Twin.chart_of_same P.chart fix
  have jam : Fixed.Stuck5 G v x f r :=
    byContradiction fun clear => bad (Twin.first_witness P.wheel P.finite good ch clear).2.2
  have way : Link (cut G v).edge r (r (x q)) (r (x t)) (x q) (x t) :=
    (jam 0 (by decide)).2.1
  rw [show r (x q) = f B from ch.read q,show r (x t) = f D from ch.read t] at way
  refine Fixed.stay_inside way ?_
  intro u w
  have m : u ∈ l := by
    induction w with
    | start => exact (P.finite.2 _ _ (P.wheel.edge q)).1
    | step _ e _ _ => exact (P.finite.2 _ _ (e.elim id (cut G v).symm)).2
  have k := w.ends
  have open' : ¬ hide u := by
    intro h
    simp only [Two,r,ite_eq_left h] at k
    rcases k with k|k <;> exact nomatch P.chart.separate k
  exact ⟨by simpa [Two,r,open'] using k,fun out => byContradiction fun n => open' ⟨m,out,n⟩⟩

theorem first_adjacent {R : V → Prop} {E : V → V → Prop} {j k : V}
    (path : Walk E R j k) (ne : j ≠ u)
    (required : ¬ Walk E (fun a => R a ∧ a ≠ u) j k) :
    ∃ a, Kempe.Adj E a u ∧ Walk E (fun a => R a ∧ a ≠ u) j a := by
  apply byContradiction
  intro no
  apply required
  clear required
  induction path with
  | start h => exact .start ⟨h,ne⟩
  | step _ e h ih =>
    refine ih.step e ⟨h,?_⟩
    rintro rfl
    exact no ⟨_,e,ih⟩

def Setup.bdBranch (P : Setup G v x l f c) (σ : Bits G v x l c) (u : V)
    (j : Seat) (a : V) :=
  Walk (cut G v).edge (fun z => z ≠ u ∧ Two (P.start σ) (f B) (f D) z) (x j) a

theorem Setup.fixed_fork (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (m : P.owner u = some i) (color : P.start σ u = f B) (must : P.mustPass σ u) :
    ∃ a d, a ≠ d ∧ (cut G v).edge u a ∧ (cut G v).edge u d ∧
      P.start σ a = f D ∧ P.start σ d = f D ∧
      (∃ b, P.gateAt fs i a b) ∧ (∃ b, P.gateAt fs i d b) ∧
      P.bdBranch σ u q a ∧ P.bdBranch σ u t d := by
  let R := fun z => Two (P.start σ) (f B) (f D) z ∧
    (P.owner z ≠ some i → P.outNeighbor i z)
  have path : Walk (cut G v).edge R (x q) (x t) := P.pruned_bd bad σ i
  have rim (j) : x j ≠ u := fun h => P.rim_outside i j (h.symm ▸ m)
  have no : ¬ P.bdThrough σ (fun z => z ≠ u) := fun r => must _ r rfl
  have avoid : ¬ Walk (cut G v).edge (fun a => R a ∧ a ≠ u) (x q) (x t) := by
    intro w
    exact no (Fixed.stay_inside w (fun _ j => ⟨j.ends.2,j.ends.1.1⟩))
  have tip {j k} (way : Walk (cut G v).edge R (x j) (x k))
      (off : ¬ Walk (cut G v).edge (fun a => R a ∧ a ≠ u) (x j) (x k)) :
      ∃ a, (cut G v).edge u a ∧ P.start σ a = f D ∧
        (∃ b, P.gateAt fs i a b) ∧ P.bdBranch σ u j a := by
    obtain ⟨a,e,walk⟩ := first_adjacent way (rim j) off
    have ua : (cut G v).edge u a := e.elim (cut G v).symm id
    have ad := walk.ends.1.1.resolve_left (fun k =>
      (valid (pin := lanePin x l) P.proper σ).1 u a ua (color.trans k.symm))
    have out : P.owner a ≠ some i := by
      intro r
      rcases P.start_inside r σ with h|h <;> exact nomatch P.chart.separate (ad.symm.trans h)
    exact ⟨a,ua,ad,P.contact_gate surface links out (walk.ends.1.2 out) m ((cut G v).symm ua),
      Fixed.stay_inside walk (fun _ j => ⟨j.ends.2,j.ends.1.1⟩)⟩
  obtain ⟨a,e,ca,ga,pa⟩ := tip path avoid
  obtain ⟨d,h,cd,gd,pd⟩ := tip (Reduction.reverse_walk path) (fun w => avoid (Reduction.reverse_walk w))
  refine ⟨a,d,?_,e,h,ca,cd,ga,gd,pa,pd⟩
  rintro rfl
  exact no (Walk.append pa (Reduction.reverse_walk pd))

end Xinghan.Joint
