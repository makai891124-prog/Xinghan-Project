import FifteenMeetingParity

/-!
不给已知四色。正反一致且每面恰一次居中的表可以补成全部坐标架，当且仅当沿居中边行走的任何闭路都有偶数步。面表使用原工程精确性假设。
-/
namespace Xinghan.Marked.Meeting

open Xinghan.Reduction Xinghan.Joint
open Xinghan.Boundary (Color)
open Xinghan.Ten (Face)
open MovingOrigin (Place Chart)

variable {S : Type} {G : Graph S} {p q f r : S → Bool} {fs : List (Face S)}
variable {v w : S → S → Bool} {i j k a b : S} {s : List S}

def NoOdd (G : Graph S) (v : S → S → Bool) :=
  ∀ n, ∀ h : 0 < n, ∀ a : Fin n → S, Moving.Allowed (Middle G v) h a → n % 2 = 0

theorem mid_ways (u : Symmetric G v) : Compass.BothWays (Middle G v) :=
  fun _ _ e => ⟨G.symm e.1,(u _ _ e.1).symm.trans e.2⟩

theorem mid_irr (G : Graph S) (v : S → S → Bool) : Moving.Loopless (Middle G v) :=
  fun _ _ e => Moving.irreflexive G _ _ e.1

theorem no_odd (u : Symmetric G v) : NoOdd G v ↔ ∃ q, Alternates G v q := by
  classical
  have lk : NoOdd G v ↔ Moving.Sound (Middle G v) Moving.allOn := by
    have e (n : Nat) : Compass.spin (Compass.low n) = .pos ↔ n%2=0 := by
      change Compass.spin _ = Compass.spin false ↔ _
      rw [Compass.spin_inj,Compass.low,decide_eq_false_iff_not]
      omega
    constructor
    · intro t n h a m
      rw [Moving.target_steps (mid_irr _ _) h m,e]
      exact t _ _ _ m
    intro t n h a m
    have b := t _ _ _ m
    rwa [Moving.target_steps (mid_irr _ _) h m,e] at b
  rw [lk,Moving.orientation (mid_ways u) Moving.all_alt]
  refine exists_congr fun q => ?_
  constructor
  · intro m i j l
    rw [← one,m i j l]
    exact decide_eq_true (mid_irr _ _ _ _ l)
  intro t i j l
  rw [Moving.allOn,decide_eq_true (mid_irr _ _ _ _ l)]
  exact (one _ _).mpr (t _ _ l)

theorem criterion (r : Eliminate.validFaces G fs) (g : Gauge.exact_table G fs) :
    (∃ p q, Fits G v p q) ↔ Symmetric G v ∧ Centered fs v ∧ NoOdd G v := by
  constructor
  · rintro ⟨p,q,h⟩
    have d := symmetric_of_split h.1
    exact ⟨d,required h r,(no_odd d).mpr ⟨_,h.2⟩⟩
  rintro ⟨d,m,t⟩
  obtain ⟨p,b⟩ := integrate g d (parity m)
  obtain ⟨q,c⟩ := (no_odd d).mp t
  exact ⟨_,_,b,c⟩

theorem with_atlas (sG : Supports G s) (r : Eliminate.validFaces G fs)
    (g : Gauge.exact_table G fs) :
    (∃ A, Actual G v A) ↔ Symmetric G v ∧ Centered fs v ∧ NoOdd G v := by
  rw [exact sG,← criterion r g]
  exact ⟨fun ⟨⟨p,h⟩,⟨q,k⟩⟩ => ⟨p,q,h,k⟩,fun ⟨p,q,h,k⟩ => ⟨⟨p,h⟩,⟨q,k⟩⟩⟩

end Xinghan.Marked.Meeting
