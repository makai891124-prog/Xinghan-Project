import TwelveIntegral

/-! 异侧面上的时间差。先分析一个三角面，后比较两份起点。 -/
namespace Xinghan.Joint

open Classical
open Xinghan.Ten (Time Stamp recent stamp)
open Xinghan.Shadow (Ink)
open Xinghan.Shadow.Ink

def peakAt (z : Stamp) : Prop :=
  (z 8 ∧ ¬ z 2 ∧ ¬ z 3 ∧ ¬ z 4 ∧ ¬ z 5) ∨ (¬ z 8 ∧ z 2 ∧ z 5)

def allowedPass (u z : Stamp) (d : Int) : Prop :=
  d = 0 ∨
  (dimAt u ∧ d = 2 ∧ peakAt z) ∨
  (¬ dimAt u ∧ ((d = 1 ∧ (dimAt z ↔ z 8)) ∨ (d = -1 ∧ ¬ (dimAt z ↔ z 8))))

noncomputable def passNumber (u z : Stamp) :=
  unitOf (u 4) * (unitOf (¬ winPulse (z 2) (z 3) (z 4) (z 5)) -
    unitOf (u 1) * unitOf (¬ (¬ z 1 ∧ (z 8 ↔ z 2)))) +
  unitOf (winPulse (u 2) (u 3) (u 4) (u 5)) * unitOf (¬ (z 4 ∨ z 5 ∨ z 6)) +
  unitOf (winPulse (u 3) (u 4) (u 5) (u 6)) * unitOf (¬ winPulse (z 5) (z 6) (z 7) (z 8))

set_option maxHeartbeats 6000000 in
theorem pass_size (U Y Z : Stamp)
    (u₀ : U 0) (u₈ : ¬ U 8) (y₇ : Y 7)
    (z₀ : ¬ Z 0) (left : Z 8 → ¬ Z 1 ∧ ¬ Z 9) (right : ¬ Z 8 → Z 9) (early : ¬ Z 8 → Y 1 ∨ Z 1)
    (uGap : ∀ n : Time, n.val < 8 → U n → ¬ U (n+1) ∧ ¬ U (n+2))
    (yGap : ∀ n : Time, n.val < 8 → Y n → ¬ Y (n+1) ∧ ¬ Y (n+2))
    (zGap : ∀ n : Time, n.val < 8 → Z n → ¬ Z (n+1) ∧ ¬ Z (n+2))
    (uy : ∀ t : Time, U t → ¬ Y t) (uz : ∀ t : Time, U t → ¬ Z t)
    (yz : ∀ t : Time, Y t → ¬ Z t)
    (p : ∀ n : Time, n.val < 8 → recent U n ∨ recent Y n)
    (q : ∀ n : Time, n.val < 8 → recent U n ∨ recent Z n)
    (r : ∀ n : Time, n.val < 8 → recent Y n ∨ recent Z n) :
    allowedPass U Z (passNumber U Z - passNumber Y Z) := by
  have useWindows {T : Time → Prop} (f : ∀ n, n.val < 8 → T n) :
      T 0 ∧ T 1 ∧ T 2 ∧ T 3 ∧ T 4 ∧ T 5 ∧ T 6 ∧ T 7 :=
    ⟨f 0 (by decide),f 1 (by decide),f 2 (by decide),f 3 (by decide),
      f 4 (by decide),f 5 (by decide),f 6 (by decide),f 7 (by decide)⟩
  have uG := useWindows uGap
  have yG := useWindows yGap
  have zG := useWindows zGap
  have uY := useWindows (fun n _ => uy n)
  have uZ := useWindows (fun n _ => uz n)
  have yZ := useWindows (fun n _ => yz n)
  have uYC := useWindows p
  have uZC := useWindows q
  have yZC := useWindows r
  clear useWindows uGap yGap zGap uy uz yz p q r
  simp only [allowedPass,passNumber,peakAt,dimAt,unitOf,recent,winPulse,show (0 : Time) + 1 = 1 from rfl,show (0 : Time) + 2 = 2 from rfl,
    show (1 : Time) + 1 = 2 from rfl,show (1 : Time) + 2 = 3 from rfl,
    show (2 : Time) + 1 = 3 from rfl,show (2 : Time) + 2 = 4 from rfl,
    show (3 : Time) + 1 = 4 from rfl,show (3 : Time) + 2 = 5 from rfl,
    show (4 : Time) + 1 = 5 from rfl,show (4 : Time) + 2 = 6 from rfl,
    show (5 : Time) + 1 = 6 from rfl,show (5 : Time) + 2 = 7 from rfl,
    show (6 : Time) + 1 = 7 from rfl,show (6 : Time) + 2 = 8 from rfl,
    show (7 : Time) + 1 = 8 from rfl,show (7 : Time) + 2 = 9 from rfl] at *
  by_cases on : Z 8 <;> grind (branches := 600) -mbtc only


theorem seam_bit {z : Time → Ink} (oz : OpenTime z)
    (seam : (z 0 = B ∧ stamp z 8) ∨ (z 0 = C ∧ stamp z 9)) :
    z 0 = B ↔ stamp z 8 := by
  rcases seam with ⟨b,e⟩|⟨c,d⟩
  · exact iff_of_true b e
  exact iff_of_false (by simp [c]) (fun h => nomatch ((oz 8 (by decide)).1.mpr h).symm.trans d)

theorem pass_number {u z : Time → Ink} (ou : OpenTime u) (oz : OpenTime z)
    (seam : (z 0 = B ∧ stamp z 8) ∨ (z 0 = C ∧ stamp z 9)) :
    passEdge u z = passNumber (stamp u) (stamp z) := by
  unfold passEdge passNumber winPulse
  rw [pulse4 oz,pulse1 oz,pulse4 ou,a_six oz,pulse5 ou,pulse7 oz,seam_bit oz seam]
  have z0 : ¬ stamp z 0 := by rcases seam with h|h <;> simp [stamp,h.1]
  simp only [z0,not_false_eq_true,true_and]

theorem pass_allow {u v z : Time → Ink} (cu : Ten.Clock u) (cv : Ten.Clock v)
    (au : Ten.Avoid (stamp u)) (oz : OpenTime z)
    (uv : ∀ t, u t ≠ v t) (uz : ∀ t, u t ≠ z t) (vz : ∀ t, v t ≠ z t)
    (seam : (z 0 = B ∧ stamp z 8) ∨ (z 0 = C ∧ stamp z 9))
    (u0 : stamp u 0) (v7 : stamp v 7) :
    allowedPass (stamp u) (stamp z) (passEdge u z - passEdge v z) := by
  have ou : OpenTime u := fun k _ => cu k
  have ov : OpenTime v := fun k _ => cv k
  have z0 : ¬ stamp z 0 := fun h => uz 0 (u0.trans h.symm)
  have left (h : stamp z 8) : ¬ stamp z 1 ∧ ¬ stamp z 9 :=
    ⟨(fun a => nomatch ((oz 0 (by decide)).2.mpr ((seam_bit oz seam).mpr h)).symm.trans a),
      fun a => nomatch ((oz 8 (by decide)).1.mpr h).symm.trans a⟩
  have tail (h : ¬ stamp z 8) := seam.resolve_left (fun m => h m.2)
  have early (h : ¬ stamp z 8) : stamp v 1 ∨ stamp z 1 := by
    apply or_iff_not_imp_left.mpr
    intro n
    have no9 : ¬ stamp v 9 := (cv.sparse 7 v7).2
    have k : v 1 = A := not_not.mp (mt (cv.notA 9).mpr
      (not_or.mpr ⟨no9,not_or.mpr ⟨(cu.pair cv uv).1 0 u0,n⟩⟩))
    have a : z 1 ≠ A := fun e => vz 1 (k.trans e.symm)
    have b : z 1 ≠ B := fun t => z0 ((oz 0 (by decide)).1.mp t)
    have c : z 1 ≠ C := fun t => nomatch (tail h).1.symm.trans ((oz 0 (by decide)).2.mp t)
    unfold stamp
    cases e : z 1 <;> grind only
  rw [pass_number ou oz seam,pass_number ov oz seam]
  exact pass_size (stamp u) (stamp v) (stamp z) u0 au.1 v7 z0 left (fun h => (tail h).2) early
    ou.gap ov.gap oz.gap (fun t a b => uv t (a.trans b.symm))
    (fun t a b => uz t (a.trans b.symm)) (fun t a b => vz t (a.trans b.symm))
    (open_cover ou ov uv) (open_cover ou oz uz) (open_cover ov oz vz)

end Xinghan.Joint
