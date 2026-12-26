import SixFactors

/-!
# 同步对边的第三点传递

把相邻两个角色的命中量化为连续窗口内的 D 指示量。
窗口约束全部取自同一三角面的三个顶点。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Shadow (Ink)
open Xinghan.Shadow.Ink
open Xinghan.Ten (Time Stamp stamp Clock Pair Avoid Follows recent)

variable {u v y : Time → Ink}

theorem pulse_from_stamp {p q : Ink} {a b : Prop} (f : Follows p q)
    (ca : p = C ↔ a) (bb : p = B ↔ b) :
    ((p = A ∧ q = A) ∨ (p = C ∧ q = D)) ↔
      (¬ b ∧ p ≠ D ∧ (a ↔ q = D)) := by
  rw [← ca,← bb]
  cases p <;> cases q <;> simp_all [Follows]

theorem pulse4 (op : OpenTime y) :
    pulseAt y 4 ↔ (¬ stamp y 3 ∧ ¬ stamp y 4 ∧ (stamp y 2 ↔ stamp y 5)) :=
  pulse_from_stamp (op 4 (by decide)) (op.marks 2 (by decide)).1 (op.marks 2 (by decide)).2

theorem pulse5 (op : OpenTime y) :
    pulseAt y 5 ↔ (¬ stamp y 4 ∧ ¬ stamp y 5 ∧ (stamp y 3 ↔ stamp y 6)) :=
  pulse_from_stamp (op 5 (by decide)) (op.marks 3 (by decide)).1 (op.marks 3 (by decide)).2

theorem pulse7 (op : OpenTime y) :
    pulseAt y 7 ↔ (¬ stamp y 6 ∧ ¬ stamp y 7 ∧ (stamp y 5 ↔ stamp y 8)) :=
  pulse_from_stamp (op 7 (by decide)) (op.marks 5 (by decide)).1 (op.marks 5 (by decide)).2

theorem pulse1 (op : OpenTime y) :
    pulseAt y 1 ↔ (¬ stamp y 0 ∧ ¬ stamp y 1 ∧ (y 0 = B ↔ stamp y 2)) :=
  pulse_from_stamp (op 1 (by decide)) (op 0 (by decide)).2 (op 0 (by decide)).1

theorem a_six (op : OpenTime y) :
    y 6 = A ↔ ¬ (stamp y 4 ∨ stamp y 5 ∨ stamp y 6) := by
  have c : y 6 = C ↔ stamp y 4 := (op.marks 4 (by decide)).1
  have b : y 6 = B ↔ stamp y 5 := (op.marks 4 (by decide)).2
  rw [← c,← b]
  unfold stamp
  cases y 6 <;> decide

/- p,q 是 u 的 D₃,D₄，a..f 与 r,s,t,w,x,z 分别是 v,y 的 D₁..D₆。
    j 是 y 的 D₈。推理只使用稀疏性、接缝、同一时刻互异和连续三刻的覆盖。 -/
theorem triangle_pass_bits {p q a b c d e f r s t w x z j : Prop}
    (u : p → ¬ q)
    (v₁ : a → ¬ b ∧ ¬ c) (v₂ : b → ¬ c ∧ ¬ d) (v₃ : c → ¬ d ∧ ¬ e)
    (v₄ : d → ¬ e ∧ ¬ f) (v₅ : e → ¬ f)
    (y₁ : r → ¬ s ∧ ¬ t) (y₂ : s → ¬ t ∧ ¬ w) (y₃ : t → ¬ w ∧ ¬ x)
    (y₄ : w → ¬ x ∧ ¬ z) (y₅ : x → ¬ z)
    (seam₁ : j → ¬ r ∧ ¬ z) (seam₂ : ¬ j → a ∨ r)
    (off₁ : p → ¬ c ∧ ¬ t) (off₂ : q → ¬ d ∧ ¬ w)
    (off₃ : (a → ¬ r) ∧ (b → ¬ s) ∧ (c → ¬ t) ∧ (d → ¬ w) ∧ (e → ¬ x) ∧ (f → ¬ z))
    (uv₁ : p ∨ a ∨ b ∨ c) (uv₂ : p ∨ q ∨ b ∨ c ∨ d)
    (uv₃ : p ∨ q ∨ c ∨ d ∨ e) (uv₄ : q ∨ d ∨ e ∨ f)
    (uy₁ : p ∨ r ∨ s ∨ t) (uy₂ : p ∨ q ∨ s ∨ t ∨ w)
    (uy₃ : p ∨ q ∨ t ∨ w ∨ x) (uy₄ : q ∨ w ∨ x ∨ z)
    (vy₁ : a ∨ b ∨ c ∨ r ∨ s ∨ t)
    (vy₂ : b ∨ c ∨ d ∨ s ∨ t ∨ w) (vy₃ : c ∨ d ∨ e ∨ t ∨ w ∨ x)
    (vy₄ : d ∨ e ∨ f ∨ w ∨ x ∨ z) (vy₅ : e ∨ f ∨ x ∨ z) (vy₆ : f ∨ z ∨ j) :
    unitOf q * unitOf (¬ (¬ t ∧ ¬ w ∧ (s ↔ x))) +
      unitOf (¬ p ∧ ¬ q) * unitOf (¬ (w ∨ x ∨ z)) +
      unitOf (¬ p ∧ ¬ q) * unitOf (¬ (¬ z ∧ (x ↔ j))) -
      (unitOf d * (unitOf (¬ (¬ t ∧ ¬ w ∧ (s ↔ x))) -
        unitOf a * unitOf (¬ (¬ r ∧ (j ↔ s)))) +
       unitOf (¬ c ∧ ¬ d ∧ (b ↔ e)) * unitOf (¬ (w ∨ x ∨ z)) +
       unitOf (¬ d ∧ ¬ e ∧ (c ↔ f)) * unitOf (¬ (¬ z ∧ (x ↔ j)))) =
    unitOf (q ∧ ¬ c ∧ ¬ d ∧ ¬ (b ↔ e)) := by
  unfold unitOf
  grind


theorem across_balance (cu : Clock u) (cv : Clock v)
    (_au : Avoid (stamp u)) (av : Avoid (stamp v)) (oy : OpenTime y)
    (uv : ∀ t, u t ≠ v t) (uy : ∀ t, u t ≠ y t) (vy : ∀ t, v t ≠ y t)
    (seam : (y 0 = B ∧ stamp y 8) ∨ (y 0 = C ∧ stamp y 9))
    (u0 : stamp u 0) (u7 : stamp u 7) :
    passEdge u y - passEdge v y =
      unitOf (stamp u 4 ∧ ¬ stamp v 3 ∧ ¬ stamp v 4 ∧ ¬ (stamp v 2 ↔ stamp v 5)) := by
  have ou : OpenTime u := fun k _ => cu k
  have ov : OpenTime v := fun k _ => cv k
  have off₁ : ¬ stamp u 1 := (cu.sparse 0 u0).1
  have off₂ : ¬ stamp u 2 := (cu.sparse 0 u0).2
  have off₅ : ¬ stamp u 5 := fun k => (cu.sparse 5 k).2 u7
  have off₆ : ¬ stamp u 6 := fun k => (cu.sparse 6 k).1 u7
  have sep (n : Time) : stamp u n → ¬ stamp y n :=
    fun a b => uy n (a.trans b.symm)
  have sy (n : Time) : stamp v n → ¬ stamp y n :=
    fun a b => vy n (a.trans b.symm)
  have pair := cu.pair cv uv
  have y₀ := sep 0 u0
  have y₇ := sep 7 u7
  have v₇ := pair.1 7 u7
  have endB : y 0 = B ↔ stamp y 8 := by
    rcases seam with ⟨a,b⟩|⟨a,b⟩
    · exact iff_of_true a b
    · exact iff_of_false (fun p => nomatch a.symm.trans p)
        (fun p => nomatch (show y 9 = B from (oy 8 (by decide)).1.mpr p).symm.trans b)
  have first : stamp y 8 → ¬ stamp y 1 ∧ ¬ stamp y 6 := fun h =>
    ⟨(fun p => nomatch (show y 1 = C from (oy 0 (by decide)).2.mpr (endB.mpr h)).symm.trans p),
      fun p => (oy.gap 6 (by decide) p).2 h⟩
  have other (n : ¬ stamp y 8) : stamp v 1 ∨ stamp y 1 := by
    obtain ⟨old,_⟩ := seam.resolve_left (fun h => n h.2)
    by_cases s : stamp v 1
    · exact .inl s
    have k : v 1 = A := not_not.mp (mt (cv.notA 9).mpr
      (not_or.mpr ⟨av.2,not_or.mpr ⟨pair.1 0 u0,s⟩⟩))
    have a : y 1 ≠ A := fun h => vy 1 (k.trans h.symm)
    have b : y 1 ≠ B := fun h => y₀ ((oy 0 (by decide)).1.mp h)
    have c : y 1 ≠ C := fun h => nomatch old.symm.trans ((oy 0 (by decide)).2.mp h)
    right
    unfold stamp
    cases f : y 1 <;> simp_all only [ne_eq,not_true_eq_false]
  have step (n : Time) (m : n.val < 8) :
      recent (stamp u) n ∨ recent (stamp y) n :=
    or_iff_not_imp_left.mpr (oy.fill cu uy n m)
  have turn (n : Time) (m : n.val < 8) :
      recent (stamp v) n ∨ recent (stamp y) n :=
    or_iff_not_imp_left.mpr (oy.fill cv vy n m)
  have pf := triangle_pass_bits (p := stamp u 3) (q := stamp u 4)
    (a := stamp v 1) (b := stamp v 2) (c := stamp v 3) (d := stamp v 4)
    (e := stamp v 5) (f := stamp v 6)
    (r := stamp y 1) (s := stamp y 2) (t := stamp y 3) (w := stamp y 4)
    (x := stamp y 5) (z := stamp y 6) (j := stamp y 8)
    (fun a => (cu.sparse 3 a).1)
    (cv.sparse 1) (cv.sparse 2) (cv.sparse 3) (cv.sparse 4) (fun a => (cv.sparse 5 a).1)
    (oy.gap 1 (by decide)) (oy.gap 2 (by decide)) (oy.gap 3 (by decide))
    (oy.gap 4 (by decide)) (fun a => (oy.gap 5 (by decide) a).1)
    first other (fun t => ⟨pair.1 3 t,sep 3 t⟩) (fun t => ⟨pair.1 4 t,sep 4 t⟩)
    ⟨sy 1,sy 2,sy 3,sy 4,sy 5,sy 6⟩
    (by have cut : (stamp u 1 ∨ stamp u 2 ∨ stamp u 3) ∨ (stamp v 1 ∨ stamp v 2 ∨ stamp v 3) := pair.2 1
        simpa [or_assoc,off₁,off₂] using cut)
    (by have cut : (stamp u 2 ∨ stamp u 3 ∨ stamp u 4) ∨ (stamp v 2 ∨ stamp v 3 ∨ stamp v 4) := pair.2 2
        simpa [or_assoc,off₂] using cut)
    (by have cut : (stamp u 3 ∨ stamp u 4 ∨ stamp u 5) ∨ (stamp v 3 ∨ stamp v 4 ∨ stamp v 5) := pair.2 3
        simpa [or_assoc,off₅] using cut)
    (by have cut : (stamp u 4 ∨ stamp u 5 ∨ stamp u 6) ∨ (stamp v 4 ∨ stamp v 5 ∨ stamp v 6) := pair.2 4
        simpa [or_assoc,off₅,off₆] using cut)
    (by have cut : (stamp u 1 ∨ stamp u 2 ∨ stamp u 3) ∨ (stamp y 1 ∨ stamp y 2 ∨ stamp y 3) := step 1 (by decide)
        simpa [or_assoc,off₁,off₂] using cut)
    (by have cut : (stamp u 2 ∨ stamp u 3 ∨ stamp u 4) ∨ (stamp y 2 ∨ stamp y 3 ∨ stamp y 4) := step 2 (by decide)
        simpa [or_assoc,off₂] using cut)
    (by have cut : (stamp u 3 ∨ stamp u 4 ∨ stamp u 5) ∨ (stamp y 3 ∨ stamp y 4 ∨ stamp y 5) := step 3 (by decide)
        simpa [or_assoc,off₅] using cut)
    (by have cut : (stamp u 4 ∨ stamp u 5 ∨ stamp u 6) ∨ (stamp y 4 ∨ stamp y 5 ∨ stamp y 6) := step 4 (by decide)
        simpa [or_assoc,off₅,off₆] using cut)
    (by have cut : (stamp v 1 ∨ stamp v 2 ∨ stamp v 3) ∨ (stamp y 1 ∨ stamp y 2 ∨ stamp y 3) := turn 1 (by decide)
        simpa [or_assoc] using cut)
    (by have cut : (stamp v 2 ∨ stamp v 3 ∨ stamp v 4) ∨ (stamp y 2 ∨ stamp y 3 ∨ stamp y 4) := turn 2 (by decide)
        simpa [or_assoc] using cut)
    (by have cut : (stamp v 3 ∨ stamp v 4 ∨ stamp v 5) ∨ (stamp y 3 ∨ stamp y 4 ∨ stamp y 5) := turn 3 (by decide)
        simpa [or_assoc] using cut)
    (by have cut : (stamp v 4 ∨ stamp v 5 ∨ stamp v 6) ∨ (stamp y 4 ∨ stamp y 5 ∨ stamp y 6) := turn 4 (by decide)
        simpa [or_assoc] using cut)
    (by have cut : (stamp v 5 ∨ stamp v 6 ∨ stamp v 7) ∨ (stamp y 5 ∨ stamp y 6 ∨ stamp y 7) := turn 5 (by decide)
        simpa [or_assoc,v₇,y₇] using cut)
    (by have cut : (stamp v 6 ∨ stamp v 7 ∨ stamp v 8) ∨ (stamp y 6 ∨ stamp y 7 ∨ stamp y 8) := turn 6 (by decide)
        simpa [or_assoc,v₇,y₇,av.1] using cut)
  simp only [passEdge,pulse4 ou,pulse5 ou,pulse4 ov,pulse5 ov,pulse4 oy,pulse1 oy,
    pulse7 oy,a_six oy,off₁,off₂,off₅,off₆,y₀,y₇,endB,not_false_eq_true,true_and,
    iff_false,and_comm] at pf ⊢
  simpa [unitOf] using pf

end Xinghan.Joint
