import RimProbeWheelBeat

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

lemma quarterBeat.pair
    (q : quarterBeat B a N) (r : markRun R x B)
    (u : omitAt R x a b) (v : omitAt R x a c) (w : omitAt R x b c)
    (k : arcPitch B b N j + arcPitch B c N j = 0) :
    startsHand B b c N j ∨ startsHand B c b N j := by
  have s (m : ℕ) (l : B m b = q2) (h : B m c = q2) :=
    r.apart m _ _ w (l.trans h.symm)
  rcases q.side r u (show arcPitch B b N j = 0 by omega) with l|l <;>
    rcases q.side r v (show arcPitch B c N j = 0 by omega) with h|h
  · exact (s _ l h).elim
  · exact .inl ⟨l,h⟩
  · exact .inr ⟨h,l⟩
  exact (s _ l h).elim

lemma startsHand.keep (r : markRun R x B) (s : c ≠ x)
    (d : startsHand B b c N j)
    (k : startsHand B b c N (j+1) ∨ startsHand B c b N (j+1)) :
    startsHand B b c N (j+1) := by
  apply k.resolve_right
  intro v
  have l := (r.sparse s d.2).2
  rw [show N+4*j+3+2=N+4*(j+1)+1 by omega] at l
  exact l v.1

lemma startsHand.echo (r : markRun R x B) (s : c ≠ x)
    (d : startsHand B b c N j)
    (k : startsHand B b c N (j+1) ∨ startsHand B c b N (j+1))
    (m : startsHand B b c N (j+2) ∨ startsHand B c b N (j+2)) :
    B (N+4*j+1) b = q2 ∧ B (N+4*j+11) c = q2 := by
  refine ⟨d.1,?_⟩
  rw [show N+4*j+11=N+4*(j+2)+3 by omega]
  exact ((d.keep r s k).keep r s m).2
end Frontier

end Xinghan.Plane
