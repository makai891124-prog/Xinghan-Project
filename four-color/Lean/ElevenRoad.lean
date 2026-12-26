import TenDivide

/-!
# 从共同入口到丢失入口只需经过一个内点

临时将邻点全在 i 内的外点 A 同时改为 D。这个操作只会缩小 AC 子图。
用整个同边界纤维的钉住性质，即使新着色不受阻，仍能找到通向五圈的路。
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


theorem Setup.ac_disjoint (P : Setup G v x l f c) (hs : P.live σ)
    (left : Link (cut G v).edge (P.start σ) (f A) (f C) (x p) u)
    (right : Link (cut G v).edge (P.start σ) (f A) (f C) (x s) u) : False := by
  obtain ⟨_,hw,bw⟩ := P.cross_meet left right (P.bd_walk hs)
  exact P.cross_distinct (hw.elim id id) bw rfl

theorem Setup.rim_outside (P : Setup G v x l f c) (i : K G v x l c) (j : Seat) :
    P.owner (x j) ≠ some i := by
  have pin : lanePin x l (x j) := .inr ⟨j,rfl⟩
  simp [Setup.owner,tag_pin _ _ pin]

theorem Setup.start_inside (P : Setup G v x l f c) (m : P.owner u = some i)
    (σ : Bits G v x l c) : P.start σ u = f B ∨ P.start σ u = f C :=
  Fixed.two_in_one_bit _ _ _ (fun h => nomatch P.chart.separate h) P.pair
    ((congrFun (valid (pin := lanePin x l) P.proper σ).2.2 u).trans (P.owner_tag m).1)

def Setup.outNeighbor (P : Setup G v x l f c) (i : K G v x l c) (u : V) :=
  ∃ w, (cut G v).edge u w ∧ P.owner w ≠ some i

theorem Setup.pruned_ac (P : Setup G v x l f c) (hs : P.live σ)
    (ρ : Bits G v x l c) (mem : b ∈ l) (ac : Two (P.start ρ) (f A) (f C) b)
    (next : P.outNeighbor i b) :
    ∃ j, Walk (cut G v).edge
      (fun u => Two (P.start ρ) (f A) (f C) u ∧
        (P.owner u ≠ some i → P.outNeighbor i u)) b (x j) := by
  let hide := fun u => u ∈ l ∧ P.owner u ≠ some i ∧ ¬ P.outNeighbor i u
  let r := fun u => if hide u then f D else P.start ρ u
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
  have ne : (f A).1 ≠ (f C).1 := by
    intro eq
    rcases Fixed.two_in_one_bit (f B) (f C) (f A) (fun h => nomatch P.chart.separate h)
      P.pair (eq.trans P.pair.symm) with h|h <;> exact nomatch P.chart.separate h
  have no : ¬ hide b := fun h => h.2.2 next
  have new : Two r (f A) (f C) b := by simpa [Two,r,no] using ac
  obtain ⟨j,path⟩ := P.all_pinned hs good fix _ _ ne _ mem new
  refine ⟨j,Fixed.stay_inside path ?_⟩
  intro u w
  have m : u ∈ l := by
    induction w with
    | start => exact mem
    | step _ e _ _ => exact (P.finite.2 _ _ (e.elim id (cut G v).symm)).2
  have k := w.ends
  have open' : ¬ hide u := by
    intro h
    simp only [Two,r,ite_eq_left h] at k
    rcases k with k|k <;> exact nomatch P.chart.separate k
  exact ⟨by simpa [Two,r,open'] using k,fun out => byContradiction fun n => open' ⟨m,out,n⟩⟩


theorem Setup.contact_gate (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (out : P.owner u ≠ some i)
    (next : P.outNeighbor i u) (inside : P.owner y = some i) (e : (cut G v).edge u y) :
    ∃ w, P.gateAt fs i u w := by
  obtain ⟨a,w,yes,no,face⟩ := links u (fun k => P.owner k = some i) ⟨y,e,inside⟩ next
  exact ⟨w,face.imp (fun h => P.link_edge surface h yes out no)
    (fun h => P.link_edge surface h yes no out)⟩

theorem Setup.no_common_rim (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live τ) (old : Link (cut G v).edge (P.start σ) (f A) (f C) (x p) u)
    (new : Link (cut G v).edge (P.start τ) (f A) (f C) (x s) u) (j : Seat) :
    u ≠ x j := by
  rintro rfl
  have a := Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper σ).2.1
  have k := Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper τ).2.1
  have read : P.start σ (x j) = f (Shadow.raw j) := by
    have h := a.read j
    cases j <;> exact h
  have choice := old.ends.imp (fun h => a.separate (read.symm.trans h))
    (fun h => a.separate (read.symm.trans h))
  cases j with
  | p => exact P.ac_disjoint ht (.start (.inl (k.read p))) new
  | q => simp [Shadow.raw] at choice
  | r => exact P.ac_disjoint hs old ((Walk.start (.inr (a.read s))).step
      (.inr (P.wheel.edge r)) (.inl (a.read r)))
  | s => exact P.ac_disjoint hs old (.start (.inr (a.read s)))
  | t => simp [Shadow.raw] at choice

/-- b 在两侧连到不同的根，且是表上唯一这样的丢失门。
从两份实现的任一份看，在 b 和另一扇门之间必有两个边长的 AC 路。 -/
theorem Setup.two_hops (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (edge : P.collar i b d)
    (old : Link (cut G v).edge (P.start σ) (f A) (f C) (x p) b)
    (new : Link (cut G v).edge (P.start τ) (f A) (f C) (x s) b)
    (only : ∀ u w, P.gateAt fs i u w →
      Link (cut G v).edge (P.start σ) (f A) (f C) (x p) u →
      Link (cut G v).edge (P.start τ) (f A) (f C) (x s) u → u = b)
    (ρ : Bits G v x l c) (root : Seat)
    (path : Link (cut G v).edge (P.start ρ) (f A) (f C) (x root) b)
    (agree : ∀ u, P.owner u ≠ some i → P.start σ u = P.start ρ u ∧ P.start τ u = P.start ρ u) :
    ∃ y a w, P.owner y = some i ∧ P.start ρ y = f C ∧ (cut G v).edge b y ∧
      (cut G v).edge y a ∧ a ≠ b ∧ P.gateAt fs i a w ∧
      Link (cut G v).edge (P.start ρ) (f A) (f C) (x root) a := by
  have ob : P.owner b ≠ some i := fun m => edge.1 (P.owner_tag m).1
  have od : P.owner d ≠ some i := fun m => edge.2.1 (P.owner_tag m).1
  obtain ⟨j,pruned⟩ := P.pruned_ac hs ρ (P.finite.2 _ _ edge.2.2.1).1 path.ends
    (i := i) ⟨d,edge.2.2.1,od⟩
  apply byContradiction
  intro none
  let R := fun u => Two (P.start ρ) (f A) (f C) u ∧
    (P.owner u ≠ some i → P.outNeighbor i u)
  let both := fun u =>
    Link (cut G v).edge (P.start σ) (f A) (f C) (x p) u ∧
    Link (cut G v).edge (P.start τ) (f A) (f C) (x s) u
  have on {u} (m : P.owner u = some i) (ac : Two (P.start ρ) (f A) (f C) u) :
      P.start ρ u = f C := by
    rcases P.start_inside m ρ with k|k
    · rcases ac with h|h <;> exact nomatch P.chart.separate (k.symm.trans h)
    · exact k
  have keep {u} (walk : Walk (cut G v).edge R b u) :
      Link (cut G v).edge (P.start ρ) (f A) (f C) (x root) u ∧
        ((P.owner u ≠ some i ∧ both u) ∨ (P.owner u = some i ∧ (cut G v).edge b u)) := by
    induction walk with
    | start => exact ⟨path,.inl ⟨ob,old,new⟩⟩
    | @step u z prev adj ok ih =>
      have e := adj.elim id (cut G v).symm
      have reach := ih.1.step adj ok.1
      refine ⟨reach,?_⟩
      rcases ih.2 with ⟨out,left,right⟩|⟨inside,bu⟩
      · by_cases mz : P.owner z = some i
        · obtain ⟨w,gate⟩ := P.contact_gate surface links out (prev.ends.2 out) mz e
          exact .inr ⟨mz,only u w gate left right ▸ e⟩
        · obtain ⟨o,n⟩ := agree z mz
          exact .inl ⟨mz,left.step adj (by unfold Two; rw [o]; exact ok.1),
            right.step adj (by unfold Two; rw [n]; exact ok.1)⟩
      · have cu := on inside prev.ends.1
        have out : P.owner z ≠ some i :=
          fun mz => (valid (pin := lanePin x l) P.proper ρ).1 u z e (cu.trans (on mz ok.1).symm)
        obtain ⟨w,gate⟩ := P.contact_gate surface links out (ok.2 out) inside ((cut G v).symm e)
        have eq : z = b := byContradiction fun n => none ⟨u,z,w,inside,cu,bu,e,n,gate,reach⟩
        exact .inl ⟨out,eq.symm ▸ (show both b from ⟨old,new⟩)⟩
  rcases (keep pruned).2 with ⟨_,left,right⟩|⟨inside,_⟩
  · exact P.no_common_rim hs ht left right j rfl
  · exact P.rim_outside i j inside

end Xinghan.Joint
