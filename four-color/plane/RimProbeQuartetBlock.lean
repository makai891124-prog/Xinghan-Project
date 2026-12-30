import RimProbeQuartetTurn

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {P Q L M : ℕ → Hue} {t i : ℕ} {a b c d e f g h r s : Hue}

theorem Quartet.track (k : Quartet P Q L M) :
    SingleTrack (windPair P Q) (fun j => windPair P Q (j+10)) := by
  apply verticalStep.loop k.loop (fun _ => rfl) (fun j => windPair.returning P Q j)
  intro i l
  apply (verticalStep.criterion (k.loop i)).mp
  rw [windPair.first k.first (by omega : i ≤ 10),windPair.last k.last (by omega)]
  exact k.barred i l

lemma Quartet.opposite (k : Quartet P Q L M) (u : i ≤ 10) : twoPhases (P i) (Q i) := by
  have m (j) : twoPhases (windPair P Q j) (windPair P Q (j+2)) :=
    (k.track.rotation j).half (k.track.rotation (j+1))
  have w := (m (i+6)).round (m (i+8))
  have r := (m (i+2)).round (m (i+4))
  have e : windPair P Q (i+10) = windPair P Q (i+2) := w.trans r
  rw [←windPair.first k.first u,←windPair.last k.last u,e]
  exact m i

lemma Quartet.down (k : Quartet P Q L M) (w : i < 10) : turnsDown (L i) (L (i+1)) := by
  have g : turnsDown (P i) (P (i+1)) := by
    rw [←windPair.first k.first (show i ≤ 10 by omega),←windPair.first k.first w]
    exact k.track.rotation i
  have s (j) (d : j ≤ 10) : (L j).2 ≠ (P j).2 :=
    (by unfold twoPhases; decide : ∀ a b c : Hue, twoPhases a b → a ≠ c → c ≠ b →
      c.2 ≠ a.2) _ _ _ (k.opposite d) (k.frame j d).mn (k.frame j d).nv
  have m := (by unfold turnsDown; decide : ∀ a b : Hue, turnsDown a b → a.2 ≠ b.2) _ _ g
  have n := (by decide : ∀ a b c d : Bool, a ≠ b → c ≠ a → d ≠ b → c ≠ d)
    _ _ _ _ m (s i (by omega)) (s _ w)
  exact (by unfold turnsDown tonePair; decide : ∀ a b : Hue, tonePair a b → a.2 ≠ b.2 →
    turnsDown a b) _ _ (k.lower i w) n

theorem Quartet.impossible (k : Quartet P Q L M) : False := by
  have g (i) (w : i ≤ 8) : twoPhases (L i) (L (i+2)) :=
    (k.down (show i < 10 by omega)).half (k.down (show i+1 < 10 by omega))
  have d : L 2 = L 0 := ((g 2 (by decide)).round (g 4 (by decide))).symm.trans
    (((g 6 (by decide)).round (g 8 (by decide))).symm.trans k.same)
  exact (by unfold twoPhases; decide : ∀ a b : Hue, twoPhases a b → b ≠ a)
    _ _ (g 0 (by decide)) d
end Frontier

end Xinghan.Plane
