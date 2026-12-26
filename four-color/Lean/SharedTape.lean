import CoherentJoint

/-!
# 被翻转的第三个顶点仍有一条连续记录

两端 AD 的记录可闭成钟。BC 的记录有接缝，不能强行闭合。
这里保留从 0 到 9 的九步相继关系和第十步真实终值。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph Supports cut DoubleUse)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two)
open Xinghan.BitFiber
open Xinghan.Fixed (Wheel Good Stuck5 back5 lanePin laneSupport switchCube)
open Xinghan.Twin (K)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {u z : V}

variable {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i : K G v x l c}

open Xinghan.Flux (Surface)
variable {fs : List (Ten.Face V)} {a : Bits G v x l c} {L : List (K G v x l c)}
  {j : K G v x l c} {b d : Bool}

open Xinghan.Ten (Time Stamp stamp Sparse Avoid Pair Clock recent Follows)
variable {y r w : V} {U W X Y Z : Stamp}

def OpenTime (g : Time → Ink) : Prop :=
  ∀ n : Time, n.val < 9 → Follows (g n) (g (n+1))

theorem Setup.open_time (P : Setup G v x l f c) (h : P.live σ) (m : u ∈ l) :
    OpenTime (P.history σ u) := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch h.1
  have chd := Twin.chart_of_same ch sd
  intro n hn
  have step : (n+1).val = n.val+1 := by simp [Fin.val_add]; omega
  unfold Setup.history Ten.tape Ten.weave
  by_cases k : n.val < 4
  · rw [step,ite_eq_left (show n.val < 5 by omega),ite_eq_left (show n.val+1 < 5 by omega)]
    exact Ten.links (Fixed.role5_step P.wheel s.1 ch h.1 u n.val (by omega))
  by_cases eq : n.val = 4
  · have e : n = 4 := Fin.ext eq
    subst n
    change Follows (Fixed.runRole G v x f (P.start σ) 4 u)
      (Fixed.runRole G v x f (P.half σ) 0 u)
    rw [← Ten.role_join P.wheel (d := P.half σ) hd chd h.2 (c := P.start σ) rfl m]
    exact Ten.links (Fixed.role5_step P.wheel s.1 ch h.1 u 4 (by decide))
  rw [step,ite_eq_right (show ¬ n.val < 5 by omega),ite_eq_right (show ¬ n.val+1 < 5 by omega),
    show n.val+1-5 = n.val-5+1 by omega]
  exact Ten.links (Fixed.role5_step P.wheel hd chd h.2 u (n.val-5) (by omega))

theorem Setup.time_ne (P : Setup G v x l f c) (h : P.live σ)
    (e : (cut G v).edge u y) : ∀ n, P.history σ u n ≠ P.history σ y n := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch h.1
  exact Ten.tape_edge P.wheel s.1 ch h.1 hd (Twin.chart_of_same ch sd) h.2 e

variable {g k : Time → Ink}

theorem OpenTime.marks (h : OpenTime g) (n : Time) (m : n.val < 8) :
    (g (n+2) = C ↔ stamp g n) ∧ (g (n+2) = B ↔ stamp g (n+1)) := by
  have step := h (n+1) (by simp [Fin.val_add]; omega)
  rw [Ten.two_ticks] at step
  exact ⟨step.2.trans (h n (by omega)).1,step.1⟩

theorem OpenTime.gap (h : OpenTime g) (n : Time) (m : n.val < 8) (z : stamp g n) :
    ¬ stamp g (n+1) ∧ ¬ stamp g (n+2) := by
  have b := (h n (by omega)).1.mpr z
  have c := (h.marks n m).1.mpr z
  simp [stamp,b,c]

theorem OpenTime.fill (h : OpenTime g) (hk : Clock k) (ne : ∀ n, k n ≠ g n)
    (n : Time) (m : n.val < 8) (empty : ¬ recent (stamp k) n) : recent (stamp g) n := by
  have a := not_not.mp (mt (hk.notA n).mpr empty)
  rw [recent,← (h.marks n m).1,← (h.marks n m).2]
  have off := ne (n+2)
  rw [a] at off
  change _ ∨ _ ∨ g (n+2) = D
  cases eq : g (n+2) <;> simp_all

theorem Setup.seam_ends (P : Setup G v x l f c) (h : P.live σ)
    (own : P.owner y = some i) (go : P.out σ i ≠ σ i) (m : y ∈ l) :
    (P.history σ y 0 = B ∧ stamp (P.history σ y) 8) ∨
    (P.history σ y 0 = C ∧ stamp (P.history σ y) 9) := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch h.1
  have chd := Twin.chart_of_same ch sd
  have old : f (P.history σ y 0) = P.start σ y :=
    Fixed.role5_spec P.wheel s.1 ch h.1 0 (by decide) y
  let q := Fixed.runRole G v x f (P.half σ) 5 y
  have last : f q = P.last σ y := (ite_eq_left m).symm
  have step : Follows (P.history σ y 9) q :=
    Ten.links (Fixed.role5_step P.wheel hd chd h.2 y 4 (by decide))
  have neq : f B ≠ f C := fun e => nomatch ch.separate e
  have choices (t : Bits G v x l c) : P.start t y = f B ∨ P.start t y = f C :=
    Fixed.two_in_one_bit _ _ _ neq P.pair (P.owner_tag own).1
  have finish := choices (P.out σ)
  rw [P.out_exact h] at finish
  have diff := (P.turn_iff h own).mpr go
  rcases choices σ with b|c
  · have eq := finish.resolve_left (fun e => diff (e.trans b.symm))
    have h9 := step.2.mp (ch.separate (last.trans eq))
    exact .inl ⟨ch.separate (old.trans b),((P.open_time h m) 8 (by decide)).1.mp h9⟩
  · have eq := finish.resolve_right (fun e => diff (e.trans c.symm))
    exact .inr ⟨ch.separate (old.trans c),step.1.mp (ch.separate (last.trans eq))⟩


/-- 若两端留下指定的两个空窗，第三点的首末角色强迫它填满其余空窗。 -/
theorem open_gate {p q : Time → Ink}
    (cp : Clock p) (cq : Clock q) (og : OpenTime g)
    (pg : ∀ n, p n ≠ g n) (qg : ∀ n, q n ≠ g n)
    (seam : (g 0 = B ∧ stamp g 8) ∨ (g 0 = C ∧ stamp g 9))
    (left : ¬ recent (stamp p) 1) (right : ¬ recent (stamp p) 6)
    (mid : ¬ recent (stamp q) 4) (free : q 1 = A)
    (clash : (stamp q 2 ∧ ¬ recent (stamp q) 3) ∨
      (stamp p 5 ∧ ¬ recent (stamp p) 2)) : False := by
  have gap (n : Time) := og.gap n
  rcases seam with ⟨b,t⟩|⟨c,t⟩
  · have off : ¬ stamp g 1 := by
      have k : g 1 = C := (og 0 (by decide)).2.mpr b
      simp [stamp,k]
    have first : stamp g 1 ∨ stamp g 2 ∨ stamp g 3 :=
      og.fill cp pg 1 (by decide) left
    have second : stamp g 4 ∨ stamp g 5 ∨ stamp g 6 :=
      og.fill cq qg 4 (by decide) mid
    have end6 : ¬ stamp g 6 := fun z => (gap 6 (by decide) z).2 t
    have m2 : stamp g 2 := by
      rcases first.resolve_left off with z|z
      · exact z
      exact False.elim (second.elim (gap 3 (by decide) z).1
        (fun h => h.elim (gap 3 (by decide) z).2 end6))
    have m5 := (second.resolve_left (gap 2 (by decide) m2).2).resolve_right end6
    exact clash.elim (fun h => qg 2 (Eq.trans h.1 (Eq.symm m2))) (fun h => pg 5 (Eq.trans h.1 (Eq.symm m5)))
  · have m1 : stamp g 1 := by
      have a : g 1 ≠ A := fun e => qg _ (free.trans e.symm)
      have b : g 1 ≠ B := fun e => by
        have k := (og 0 (by decide)).1.mp e
        rw [c] at k; contradiction
      have d : g 1 ≠ C := fun e => by
        have k := (og 0 (by decide)).2.mp e
        rw [c] at k; contradiction
      unfold stamp
      cases e : g 1 <;> simp_all
    have last : stamp g 6 ∨ stamp g 7 ∨ stamp g 8 := og.fill cp pg 6 (by decide) right
    have m6 : stamp g 6 := last.resolve_right
      (fun h => h.elim (fun z => (gap 7 (by decide) z).2 t)
        (fun z => by have d : B = D := ((og 8 (by decide)).1.mpr z).symm.trans t; contradiction))
    have off4 : ¬ stamp g 4 := fun z => (gap 4 (by decide) z).2 m6
    have off5 : ¬ stamp g 5 := fun z => (gap 5 (by decide) z).1 m6
    rcases clash with h|h
    · have k : stamp g 3 ∨ stamp g 4 ∨ stamp g 5 := og.fill cq qg 3 (by decide) h.2
      exact k.elim (gap 1 (by decide) m1).2 (fun e => e.elim off4 off5)
    · have k : stamp g 2 ∨ stamp g 3 ∨ stamp g 4 := og.fill cp pg 2 (by decide) h.2
      exact k.elim (gap 1 (by decide) m1).1 (fun e => e.elim (gap 1 (by decide) m1).2 off4)



/-- 每条固定 AD 对边两端的时刻窗口，受到它们共同的 BC 第三点的限制。 -/
theorem Setup.shared_gate (P : Setup G v x l f c) (h : P.live σ)
    (e : P.collar i u z) (go : P.out σ i ≠ σ i)
    (u0 : stamp (P.history σ u) 0) (v7 : stamp (P.history σ z) 7) :
    (stamp (P.history σ z) 2 → stamp (P.history σ u) 3) ∧
    (stamp (P.history σ u) 5 → stamp (P.history σ z) 4) := by
  obtain ⟨y,own,yu,zy⟩ := e.2.2.2
  have m := (P.finite.2 _ _ yu).1
  have cu := P.collar_clock h e
  have cv := P.collar_clock h (P.collar_symm e)
  have hu := cu.sparse
  have hv := cv.sparse
  have pair := P.collar_pair h e
  let U := stamp (P.history σ u)
  let R := stamp (P.history σ z)
  have v5 : ¬ R 5 := fun g => (hv 5 g).2 v7
  have v6 : ¬ R 6 := fun g => (hv 6 g).1 v7
  have u7 : ¬ U 7 := fun g => pair.1 7 g v7
  have gate := open_gate cu cv (P.open_time h m) (P.time_ne h ((cut G v).symm yu))
    (P.time_ne h zy) (P.seam_ends h own go m)
  have deny (u3 : ¬ U 3) (v4 : ¬ R 4) (u6 : ¬ U 6) (v1 : ¬ R 1)
      (test : (R 2 ∧ ¬ recent R 3) ∨ (U 5 ∧ ¬ recent U 2)) : False := by
    have free : P.history σ z 1 = A := by
      apply byContradiction
      intro bad
      have on : recent R 9 := (cv.notA 9).mpr bad
      exact on.elim (P.collar_avoid h (P.collar_symm e)).2
        (fun t => t.elim (pair.1 0 u0) v1)
    exact gate (not_or.mpr ⟨(hu 0 u0).1,not_or.mpr ⟨(hu 0 u0).2,u3⟩⟩)
      (not_or.mpr ⟨u6,not_or.mpr ⟨u7,(P.collar_avoid h e).1⟩⟩)
      (not_or.mpr ⟨v4,not_or.mpr ⟨v5,v6⟩⟩) free test
  constructor
  · intro v2
    apply byContradiction
    intro u3
    have v4 := (hv 2 v2).2
    have empty : ¬ recent R 3 := not_or.mpr ⟨(hv 2 v2).1,not_or.mpr ⟨v4,v5⟩⟩
    have p : U 3 ∨ U 4 ∨ U 5 := (pair.2 3).resolve_right empty
    have u6 : ¬ U 6 := (p.resolve_left u3).elim (fun t => (hu 4 t).2) (fun t => (hu 5 t).1)
    exact deny u3 v4 u6 (fun t => (hv 1 t).1 v2) (.inl ⟨v2,empty⟩)
  · intro u5
    apply byContradiction
    intro v4
    have u3 : ¬ U 3 := fun t => (hu 3 t).2 u5
    have empty : ¬ recent U 2 := not_or.mpr ⟨(hu 0 u0).2,not_or.mpr ⟨u3,fun t => (hu 4 t).1 u5⟩⟩
    have p : R 2 ∨ R 3 ∨ R 4 := (pair.2 2).resolve_left empty
    have v1 : ¬ R 1 := fun t => p.elim (hv 1 t).1 (fun a => a.elim (hv 1 t).2 v4)
    exact deny u3 v4 (hu 5 u5).1 v1 (.inr ⟨u5,empty⟩)


end Xinghan.Joint
