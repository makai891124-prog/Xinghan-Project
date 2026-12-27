import ElevenResidual

/-! 在零与一、五与六之间，用第五时刻的分组和根的命中还原第三点。 -/
namespace Xinghan.Joint
open Xinghan.Ten (Time Stamp recent stamp)
open Xinghan.Shadow (Ink)
open Xinghan.Shadow.Ink

def crossPhase (a b : Int) : Prop := (a = 0 ∧ b = 1) ∨ (a = 6 ∧ b = 5)

def dimAt (U : Stamp) : Prop := U 3 ∨ U 4
def quietAt (U : Stamp) : Prop := ¬ winPulse (U 2) (U 3) (U 4) (U 5)

set_option maxHeartbeats 5000000 in
theorem phase_signals (U Y Z : Stamp)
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
    (crossPhase (evenLevel Y) (oddLevel Z) →
      quietAt U ∧ quietAt Y ∧ quietAt Z ∧ (dimAt Y ↔ ¬ dimAt Z) ∧
      (U 7 ↔ dimAt U) ∧ (evenLevel Y = 0 ↔ dimAt Y) ∧
      (winPulse (Y 3) (Y 4) (Y 5) (Y 6) ↔ evenLevel Y = 6) ∧
      (winPulse (Z 3) (Z 4) (Z 5) (Z 6) ↔ evenLevel Y = 6) ∧
      (Y 3 ∨ Z 3) ∧ ¬ Y 4 ∧ ¬ Z 4 ∧ ¬ Y 5 ∧ ¬ Z 5) ∧
    (quietAt U → quietAt Y → quietAt Z → (dimAt Y ↔ ¬ dimAt Z) →
      ¬ (U 0 ↔ dimAt U) → crossPhase (evenLevel Y) (oddLevel Z)) := by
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
  simp only [crossPhase,dimAt,quietAt,evenLevel,oddLevel,recent,winPulse,show (0 : Time) + 1 = 1 from rfl,show (0 : Time) + 2 = 2 from rfl,
    show (1 : Time) + 1 = 2 from rfl,show (1 : Time) + 2 = 3 from rfl,
    show (2 : Time) + 1 = 3 from rfl,show (2 : Time) + 2 = 4 from rfl,
    show (3 : Time) + 1 = 4 from rfl,show (3 : Time) + 2 = 5 from rfl,
    show (4 : Time) + 1 = 5 from rfl,show (4 : Time) + 2 = 6 from rfl,
    show (5 : Time) + 1 = 6 from rfl,show (5 : Time) + 2 = 7 from rfl,
    show (6 : Time) + 1 = 7 from rfl,show (6 : Time) + 2 = 8 from rfl,
    show (7 : Time) + 1 = 8 from rfl,show (7 : Time) + 2 = 9 from rfl] at *
  by_cases on : U 0 <;> grind (branches := 320) -mbtc only

def gatePhase (k n : Int) := crossPhase k n ∨ crossPhase n k

def fixedTrace (u y z : Stamp) :=
  quietAt u ∧ quietAt y ∧ quietAt z ∧ (dimAt y ↔ ¬ dimAt z)

def phaseRead (y z : Time → Ink) :=
  (dimAt (stamp y) ↔ innerLevel y = 0 ∨ innerLevel y = 5) ∧
  (pulseAt y 5 ↔ innerLevel y = 5 ∨ innerLevel y = 6) ∧
  (y 5 = A ∨ y 5 = C) ∧ (z 5 = A ∨ z 5 = C)

theorem phase_clock {u y z : Time → Ink} (ou : OpenTime u) (oy : OpenTime y) (oz : OpenTime z)
    (uy : ∀ t, u t ≠ y t) (uz : ∀ t, u t ≠ z t) (yz : ∀ t, y t ≠ z t)
    (y0 : y 0 = B) (y8 : stamp y 8) (z0 : z 0 = C) (z9 : stamp z 9) :
    (gatePhase (innerLevel y) (innerLevel z) →
      fixedTrace (stamp u) (stamp y) (stamp z) ∧ (stamp u 7 ↔ dimAt (stamp u)) ∧
      phaseRead y z ∧ phaseRead z y) ∧
    (fixedTrace (stamp u) (stamp y) (stamp z) → ¬ (stamp u 0 ↔ dimAt (stamp u)) →
      gatePhase (innerLevel y) (innerLevel z)) := by
  have y₀ : ¬ stamp y 0 := fun m => nomatch y0.symm.trans m
  have y₁ : ¬ stamp y 1 := fun m => nomatch ((oy 0 (by decide)).2.mpr y0).symm.trans m
  have z₀ : ¬ stamp z 0 := fun m => nomatch z0.symm.trans m
  have result := phase_signals (stamp u) (stamp y) (stamp z) y₀ y₁ z₀ y8 z9
    ou.gap oy.gap oz.gap (fun n a b => uy n (a.trans b.symm))
    (fun n a b => uz n (a.trans b.symm)) (fun n a b => yz n (a.trans b.symm))
    (open_cover ou oy uy) (open_cover ou oz uz) (open_cover oy oz yz)
  have impossible : ¬ crossPhase (oddLevel (stamp z)) (evenLevel (stamp y)) := by
    unfold crossPhase oddLevel
    grind only
  simp only [gatePhase,phaseRead,innerLevel,y0,z0,reduceCtorEq,ite_true,ite_false,impossible,or_false]
  constructor
  · intro phase
    obtain ⟨qu,qy,qz,op,u7,l,py,pz,_,ny,nz,nY,nZ⟩ := result.1 phase
    have ac {r} (o : OpenTime r) (f : ¬ stamp r 4) (g : ¬ stamp r 5) : r 5 = A ∨ r 5 = C := by
      have no : r 5 ≠ B := mt (o.marks 3 (by decide)).2.mp f
      unfold stamp at g
      cases k : r 5 <;> grind only
    have eq {g} (o : OpenTime g) : pulseAt g 5 ↔
        winPulse (stamp g 3) (stamp g 4) (stamp g 5) (stamp g 6) := window_pulse o 3 (by decide)
    rw [eq oy,eq oz]
    have ya := ac oy ny nY
    have za := ac oz nz nZ
    exact ⟨⟨qu,qy,qz,op⟩,u7,⟨by grind [crossPhase],by grind [crossPhase],ya,za⟩,
      ⟨by grind [crossPhase],by grind [crossPhase],za,ya⟩⟩
  · rintro ⟨qu,qy,qz,op⟩
    exact result.2 qu qy qz op

end Xinghan.Joint
