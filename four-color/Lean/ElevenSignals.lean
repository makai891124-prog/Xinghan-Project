import ElevenAnchor

/-!
# 指定层级之间的内边迫使两侧的第五步命中相反
-/

namespace Xinghan.Joint
open Xinghan.Ten (Time)

open Xinghan.Ten (Stamp recent)

set_option maxHeartbeats 4000000 in
theorem forced_signals (U Y Z : Stamp)
    (u₈ : ¬ U 8)
    (y₀ : ¬ Y 0) (y₁ : ¬ Y 1)
    (z₀ : ¬ Z 0) (y₈ : Y 8) (z₉ : Z 9)
    (uGap : ∀ n : Time, n.val < 8 → U n → ¬ U (n+1) ∧ ¬ U (n+2))
    (yGap : ∀ n : Time, n.val < 8 → Y n → ¬ Y (n+1) ∧ ¬ Y (n+2))
    (zGap : ∀ n : Time, n.val < 8 → Z n → ¬ Z (n+1) ∧ ¬ Z (n+2))
    (uy : ∀ t : Time, U t → ¬ Y t) (uz : ∀ t : Time, U t → ¬ Z t)
    (yz : ∀ t : Time, Y t → ¬ Z t)
    (p : ∀ n : Time, n.val < 8 → recent U n ∨ recent Y n)
    (q : ∀ n : Time, n.val < 8 → recent U n ∨ recent Z n)
    (r : ∀ n : Time, n.val < 8 → recent Y n ∨ recent Z n)
    (key : (evenLevel Y = 2 ∧ oddLevel Z = 3) ∨
      (evenLevel Y = 8 ∧ (oddLevel Z = 7 ∨ oddLevel Z = 9))) :
    ((U 0 ↔ U 7) → (Y 5 ∧ Z 4 ∨ Y 4 ∧ Z 5)) ∧
    ((Y 5 ∧ Z 4 ∨ Y 4 ∧ Z 5) → (winPulse (U 3) (U 4) (U 5) (U 6) ↔ ¬ (U 0 ↔ U 7))) := by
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
  simp only [evenLevel,oddLevel,recent,winPulse,show (0 : Time) + 1 = 1 from rfl,show (0 : Time) + 2 = 2 from rfl,
    show (1 : Time) + 1 = 2 from rfl,show (1 : Time) + 2 = 3 from rfl,
    show (2 : Time) + 1 = 3 from rfl,show (2 : Time) + 2 = 4 from rfl,
    show (3 : Time) + 1 = 4 from rfl,show (3 : Time) + 2 = 5 from rfl,
    show (4 : Time) + 1 = 5 from rfl,show (4 : Time) + 2 = 6 from rfl,
    show (5 : Time) + 1 = 6 from rfl,show (5 : Time) + 2 = 7 from rfl,
    show (6 : Time) + 1 = 7 from rfl,show (6 : Time) + 2 = 8 from rfl,
    show (7 : Time) + 1 = 8 from rfl,show (7 : Time) + 2 = 9 from rfl] at *
  rcases key with key|key <;> by_cases on : U 0 <;> grind (branches := 260) -mbtc only

open Xinghan.Shadow (Ink)
open Xinghan.Shadow.Ink
open Xinghan.Ten (Time stamp)
variable {u y z : Time → Ink}

theorem forced_clock (cu : Ten.Clock u) (au : Ten.Avoid (stamp u))
    (oy : OpenTime y) (oz : OpenTime z)
    (uy : ∀ t, u t ≠ y t) (uz : ∀ t, u t ≠ z t) (yz : ∀ t, y t ≠ z t)
    (y0 : y 0 = B) (y8 : stamp y 8) (z0 : z 0 = C) (z9 : stamp z 9)
    (key : (innerLevel y = 2 ∧ innerLevel z = 3) ∨
      (innerLevel y = 8 ∧ (innerLevel z = 7 ∨ innerLevel z = 9))) :
    let pair := y 5 = D ∧ z 5 = B ∨ y 5 = B ∧ z 5 = D
    ((stamp u 0 ↔ stamp u 7) → pair) ∧
    (pair → (pulseAt u 5 ↔ ¬ (stamp u 0 ↔ stamp u 7))) := by
  have ou : OpenTime u := fun i _ => cu i
  have y₀ : ¬ stamp y 0 := fun m => nomatch y0.symm.trans m
  have y₁ : ¬ stamp y 1 := fun m => nomatch ((oy 0 (by decide)).2.mpr y0).symm.trans m
  have z₀ : ¬ stamp z 0 := fun m => nomatch z0.symm.trans m
  simp [innerLevel,y0,z0] at key
  have result := forced_signals (stamp u) (stamp y) (stamp z) au.1 y₀ y₁ z₀ y8 z9
    ou.gap oy.gap oz.gap (fun n a b => uy n (a.trans b.symm))
    (fun n a b => uz n (a.trans b.symm)) (fun n a b => yz n (a.trans b.symm))
    (open_cover ou oy uy) (open_cover ou oz uz) (open_cover oy oz yz)
    key
  have p : pulseAt u 5 ↔ winPulse (stamp u 3) (stamp u 4) (stamp u 5) (stamp u 6) :=
    window_pulse ou 3 (by decide)
  have y4 : y 5 = B ↔ stamp y 4 := (oy.marks 3 (by decide)).2
  have z4 : z 5 = B ↔ stamp z 4 := (oz.marks 3 (by decide)).2
  simp only [p,y4,z4]
  exact result

end Xinghan.Joint
