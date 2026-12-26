import SixCurrent

/-!
# 异侧面上内边权的奇偶性

若外点的 0、7 标记异侧，内边权模二就是两个内点读数的差。
窗口只在连续的时段中使用。两个内点的记录不在接缝处作周期延拓。
-/

namespace Xinghan.Joint
open Classical
open Xinghan.Shadow (Ink)
open Xinghan.Shadow.Ink
open Xinghan.Ten (Time Stamp stamp recent)

noncomputable def innerMark (y : Time → Ink) : Int :=
  unitOf (y 0 = B) + unitOf (stamp y 3) + unitOf (stamp y 5)

set_option maxHeartbeats 2000000 in
theorem opposite_signals (U Y Z : Stamp)
    (op : ¬ (U 0 ↔ U 7)) (u₈ : ¬ U 8)
    (y₀ : ¬ Y 0) (y₁ : ¬ Y 1)
    (z₀ : ¬ Z 0) (y₈ : Y 8) (z₉ : Z 9)
    (uGap : ∀ n : Time, n.val < 8 → U n → ¬ U (n+1) ∧ ¬ U (n+2))
    (yGap : ∀ n : Time, n.val < 8 → Y n → ¬ Y (n+1) ∧ ¬ Y (n+2))
    (zGap : ∀ n : Time, n.val < 8 → Z n → ¬ Z (n+1) ∧ ¬ Z (n+2))
    (uy : ∀ t : Time, U t → ¬ Y t) (uz : ∀ t : Time, U t → ¬ Z t)
    (yz : ∀ t : Time, Y t → ¬ Z t)
    (p : ∀ n : Time, n.val < 8 → recent U n ∨ recent Y n)
    (q : ∀ n : Time, n.val < 8 → recent U n ∨ recent Z n)
    (r : ∀ n : Time, n.val < 8 → recent Y n ∨ recent Z n) :

    2 ∣ (unitOf (Y 5 ∧ Z 3) - unitOf (Y 3 ∧ winPulse (Z 2) (Z 3) (Z 4) (Z 5))) -
      ((unitOf (Z 3) + unitOf (Z 5)) - (1 + unitOf (Y 3) + unitOf (Y 5))) := by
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
  simp only [recent,winPulse,unitOf,show (0 : Time) + 1 = 1 from rfl,show (0 : Time) + 2 = 2 from rfl,
    show (1 : Time) + 1 = 2 from rfl,show (1 : Time) + 2 = 3 from rfl,
    show (2 : Time) + 1 = 3 from rfl,show (2 : Time) + 2 = 4 from rfl,
    show (3 : Time) + 1 = 4 from rfl,show (3 : Time) + 2 = 5 from rfl,
    show (4 : Time) + 1 = 5 from rfl,show (4 : Time) + 2 = 6 from rfl,
    show (5 : Time) + 1 = 6 from rfl,show (5 : Time) + 2 = 7 from rfl,
    show (6 : Time) + 1 = 7 from rfl,show (6 : Time) + 2 = 8 from rfl,
    show (7 : Time) + 1 = 8 from rfl,show (7 : Time) + 2 = 9 from rfl] at *
  by_cases on : U 0 <;> grind (branches := 26) -mbtc only

variable {u y z : Time → Ink}

theorem opposite_balance (cu : Ten.Clock u) (au : Ten.Avoid (stamp u))
    (op : ¬ (stamp u 0 ↔ stamp u 7))
    (oy : OpenTime y) (oz : OpenTime z)
    (uy : ∀ t, u t ≠ y t) (uz : ∀ t, u t ≠ z t) (yz : ∀ t, y t ≠ z t)
    (y0 : y 0 = B) (y8 : stamp y 8) (z0 : z 0 = C) (z9 : stamp z 9) :
    2 ∣ innerEdge y z - (innerMark z - innerMark y) := by
  have ou : OpenTime u := fun i _ => cu i
  have y₀ : ¬ stamp y 0 := fun m => nomatch y0.symm.trans m
  have y₁ : ¬ stamp y 1 := fun m => nomatch ((oy 0 (by decide)).2.mpr y0).symm.trans m
  have z₀ : ¬ stamp z 0 := fun m => nomatch z0.symm.trans m
  have result := opposite_signals (stamp u) (stamp y) (stamp z) op au.1 y₀ y₁ z₀ y8 z9
    ou.gap oy.gap oz.gap (fun n a b => uy n (a.trans b.symm))
    (fun n a b => uz n (a.trans b.symm)) (fun n a b => yz n (a.trans b.symm))
    (open_cover ou oy uy) (open_cover ou oz uz) (open_cover oy oz yz)
  have t4 (g) (og : OpenTime g) : pulseAt g 4 ↔
      winPulse (stamp g 2) (stamp g 3) (stamp g 4) (stamp g 5) := window_pulse og 2 (by decide)
  simp only [innerEdge,innerMark,y0,z0,t4 z oz]
  simpa [unitOf] using result

end Xinghan.Joint
