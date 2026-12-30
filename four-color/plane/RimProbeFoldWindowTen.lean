import RimProbeFoldTrack

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}

lemma recursTwenty.inside (g : recursTwenty x B) (t m : ℕ)
    (d : passesEdge R x B (fromTick B 10) (t+m)) :
    passesEdge R x B (fromTick B 10) (t+m%10) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases r : m < 10
    · rwa [Nat.mod_eq_of_lt r]
    rw [show m%10 = (m-10)%10 by omega]
    apply ih _ (by omega)
    apply passesEdge.earlier _ (g _)
    rwa [show t+(m-10)+10=t+m by omega]

lemma passesThree.window (g : recursTwenty x B)
    (d : passesThree R x B (n+t.val) (n+t.val+10)) :
    ∃ i j k : Time, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      passesEdge R x B (fromTick B 10) (n+i.val) ∧
      passesEdge R x B (fromTick B 10) (n+j.val) ∧
      passesEdge R x B (fromTick B 10) (n+k.val) := by
  have u := (by decide : ∀ t : Time, t ≠ t+1 ∧ t ≠ t+2 ∧ t+1 ≠ t+2) t
  obtain ⟨a,b,c⟩ := d.pass
  rw [Nat.add_assoc] at b c
  exact ⟨t,t+1,t+2,u.1,u.2.1,u.2.2,a,g.inside n _ b,g.inside n _ c⟩
end Frontier

end Xinghan.Plane
