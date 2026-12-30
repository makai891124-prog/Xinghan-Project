import RimProbeWheelMeter

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}
variable {N m j : ℕ} {i : Fin 5}

lemma every_four (N m : ℕ) : Injective (fun i : Fin 5 => loopTick (N+4*i.val+m)) := by
  intro i j e
  have v := congrArg Fin.val e
  simp only [loopTick] at v
  apply Fin.ext
  omega

theorem quarterBeat.spoke_count (q : quarterBeat B a N) (g : recursTwenty x B)
    (d : a ≠ x) (e : b ≠ x) :
    pitchCost B N b ≤ acrossCount B a b := by
  unfold pitchCost acrossCount
  refine wheel_count_le _ (every_four N 2) (fun _ => Finset.mem_univ _) ?_
  intro i
  unfold arcPitch
  split_ifs with l r
  · exact le_rfl
  · exfalso
    apply r
    apply acrossMark.tick g d e
    refine .inr ⟨l,?_⟩
    rw [show N+4*i.val+2+10=N+4*(i.val+3) by omega]
    exact q _
  all_goals exact Nat.zero_le _

theorem echoCost.count (g : recursTwenty x B) (d : b ≠ x) (e : c ≠ x) :
    echoCost B N b c ≤ acrossCount B b c := by
  unfold echoCost acrossCount
  refine wheel_count_le _ (every_four N 1) (fun _ => Finset.mem_univ _) ?_
  intro i
  unfold arcEcho
  split_ifs with l r
  · exact le_rfl
  · exfalso
    apply r
    exact acrossMark.tick g d e (n:=N+4*i.val+1) l
  all_goals exact Nat.zero_le _
end Frontier

end Xinghan.Plane
