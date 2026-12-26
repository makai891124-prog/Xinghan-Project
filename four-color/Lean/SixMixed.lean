import SixFactors

/-!
# 一个 AD 顶点和两个反向翻转点共面的消去式

时刻窗在靠近接缝的位置不循环。三张记录各自满足间距限制，
每个时刻的同一角色不能由两角共用。将命中写为窗口两端相同，
以三角面上的相容性给出两个有向传递量之差。
-/

namespace Xinghan.Joint
open Classical
open Xinghan.Shadow (Ink)
open Xinghan.Shadow.Ink
open Xinghan.Ten (Time Stamp stamp recent)

def winPulse (p q r s : Prop) := ¬ q ∧ ¬ r ∧ (p ↔ s)

set_option maxHeartbeats 2000000 in
theorem mixed_signals (U Y Z : Stamp)
    (y₀ : ¬ Y 0) (y₁ : ¬ Y 1)
    (z₀ : ¬ Z 0) (z₈ : ¬ Z 8) (y₈ : Y 8) (z₉ : Z 9)
    (uGap : ∀ n : Time, n.val < 8 → U n → ¬ U (n+1) ∧ ¬ U (n+2))
    (yGap : ∀ n : Time, n.val < 8 → Y n → ¬ Y (n+1) ∧ ¬ Y (n+2))
    (zGap : ∀ n : Time, n.val < 8 → Z n → ¬ Z (n+1) ∧ ¬ Z (n+2))
    (uy : ∀ t : Time, U t → ¬ Y t) (uz : ∀ t : Time, U t → ¬ Z t)
    (yz : ∀ t : Time, Y t → ¬ Z t)
    (p : ∀ n : Time, n.val < 8 → recent U n ∨ recent Y n)
    (q : ∀ n : Time, n.val < 8 → recent U n ∨ recent Z n)
    (r : ∀ n : Time, n.val < 8 → recent Y n ∨ recent Z n) :
    let F := fun (V : Stamp) (h₁ : Prop) =>
      unitOf (U 4) * (unitOf (¬ winPulse (V 2) (V 3) (V 4) (V 5)) -
        unitOf (U 1) * unitOf (¬ h₁)) +
      unitOf (winPulse (U 2) (U 3) (U 4) (U 5)) * unitOf (¬ recent V 4) +
      unitOf (winPulse (U 3) (U 4) (U 5) (U 6)) *
        unitOf (¬ winPulse (V 5) (V 6) (V 7) (V 8))
    F Z (¬ Z 1 ∧ ¬ Z 2) - F Y (Y 2) =
      unitOf (Y 5 ∧ Z 3) - unitOf (Y 3 ∧ winPulse (Z 2) (Z 3) (Z 4) (Z 5)) := by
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
  by_cases on : U 4 <;> simp only [on,ite_true,ite_false,Int.zero_mul,Int.one_mul] <;>
    grind (branches := 22) -mbtc only

variable {u y z : Time → Ink}

theorem open_a (oy : OpenTime y) (n : Time) (bound : n.val < 8) :
    y (n + 2) = A ↔ ¬ recent (stamp y) n := by
  obtain ⟨c,b⟩ := oy.marks n bound
  rw [recent,← c,← b]
  unfold stamp
  cases y (n + 2) <;> simp

theorem open_cover (oy : OpenTime y) (oz : OpenTime z) (ne : ∀ t, y t ≠ z t)
    (n : Time) (bound : n.val < 8) : recent (stamp y) n ∨ recent (stamp z) n := by
  apply or_iff_not_imp_left.mpr
  intro h
  exact byContradiction fun k =>
    ne _ (((open_a oy n bound).mpr h).trans ((open_a oz n bound).mpr k).symm)

theorem window_pulse (oy : OpenTime y) (n : Time) (bound : n.val < 7) :
    pulseAt y (n+2) ↔ winPulse (stamp y n) (stamp y (n+1))
      (stamp y (n+2)) (stamp y (n+2+1)) := by
  have low : n.val < 8 := by omega
  have high : (n+1).val < 8 := by simp only [Fin.val_add]; omega
  have shift : n+2+1 = n+1+2 := by
    apply Fin.ext
    simp only [Fin.val_add]
    omega
  have sp := oy.gap n low
  rw [pulseAt,shift,open_a oy n low,open_a oy _ high,(oy.marks n low).1]
  unfold winPulse recent
  rw [Ten.two_ticks]
  change (¬ _ ∧ ¬ _) ∨ (stamp y n ∧ stamp y (n+1+2)) ↔ _
  grind only

theorem pulse_one_B (oy : OpenTime y) (start : y 0 = B) :
    pulseAt y 1 ↔ stamp y 2 := by
  have c : y 1 = C := (oy 0 (by decide)).2.mpr start
  unfold pulseAt
  rw [c]
  simp
  rfl

theorem pulse_one_C (oz : OpenTime z) (start : z 0 = C) :
    pulseAt z 1 ↔ ¬ stamp z 1 ∧ ¬ stamp z 2 := by
  have b : z 1 ≠ B := fun m => nomatch start.symm.trans ((oz 0 (by decide)).1.mp m)
  have c : z 1 ≠ C := fun m => nomatch start.symm.trans ((oz 0 (by decide)).2.mp m)
  have a : z 1 = A ↔ ¬ stamp z 1 := by
    unfold stamp
    cases h : z 1 <;> simp [h] at b c ⊢
  have z₀ : ¬ stamp z 0 := fun m => nomatch start.symm.trans m
  have r : z 2 = A ↔ ¬ (stamp z 0 ∨ stamp z 1 ∨ stamp z 2) := open_a oz 0 (by decide)
  change (z 1 = A ∧ z 2 = A) ∨ (z 1 = C ∧ z 2 = D) ↔ _
  simp [a,c,r,z₀]

theorem mixed_balance (cu : Ten.Clock u) (_au : Ten.Avoid (stamp u))
    (oy : OpenTime y) (oz : OpenTime z)
    (uy : ∀ t, u t ≠ y t) (uz : ∀ t, u t ≠ z t) (yz : ∀ t, y t ≠ z t)
    (y0 : y 0 = B) (y8 : stamp y 8) (z0 : z 0 = C) (z9 : stamp z 9) :
    passEdge u z - passEdge u y = innerEdge y z := by
  have ou : OpenTime u := fun i _ => cu i
  have y₀ : ¬ stamp y 0 := fun m => nomatch y0.symm.trans m
  have y₁ : ¬ stamp y 1 := fun m => nomatch ((oy 0 (by decide)).2.mpr y0).symm.trans m
  have z₀ : ¬ stamp z 0 := fun m => nomatch z0.symm.trans m
  have z₈ : ¬ stamp z 8 := fun m => nomatch ((oz 8 (by decide)).1.mpr m).symm.trans z9
  have result := mixed_signals (stamp u) (stamp y) (stamp z) y₀ y₁ z₀ z₈ y8 z9
    ou.gap oy.gap oz.gap (fun n a b => uy n (a.trans b.symm))
    (fun n a b => uz n (a.trans b.symm)) (fun n a b => yz n (a.trans b.symm))
    (open_cover ou oy uy) (open_cover ou oz uz) (open_cover oy oz yz)
  have t4 (g) (og : OpenTime g) : pulseAt g 4 ↔
      winPulse (stamp g 2) (stamp g 3) (stamp g 4) (stamp g 5) := window_pulse og 2 (by decide)
  have t5 : pulseAt u 5 ↔
      winPulse (stamp u 3) (stamp u 4) (stamp u 5) (stamp u 6) := window_pulse ou 3 (by decide)
  have t7 (g) (og : OpenTime g) : pulseAt g 7 ↔
      winPulse (stamp g 5) (stamp g 6) (stamp g 7) (stamp g 8) := window_pulse og 5 (by decide)
  have t6 (g) (og : OpenTime g) : g 6 = A ↔ ¬ recent (stamp g) 4 := open_a og 4 (by decide)
  simp only [passEdge,innerEdge,pulse_one_B oy y0,pulse_one_C oz z0,
    t4 u ou,t4 y oy,t4 z oz,t5,t6 y oy,t6 z oz,t7 y oy,t7 z oz]
  exact result

end Xinghan.Joint
