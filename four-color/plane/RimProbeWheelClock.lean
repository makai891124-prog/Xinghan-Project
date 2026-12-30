import RimProbeWheelDegree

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

lemma rotorAt.quarters (y : rotorAt (fromTick B n) a) :
    ∃ N, quarterBeat B a N := by
  have p : ∃ t, fromTick B n (2*t+3) a = q2 := by
    by_cases e : fromTick B n (2*0+3) a = q2
    · exact ⟨0,e⟩
    exact ⟨1,by_contra fun k => e ((y.odd_change 0).mpr k)⟩
  obtain ⟨t,d⟩ := p
  have r (j : ℕ) : fromTick B n (2*(t+2*j)+3) a = q2 := by
    induction j with
    | zero => simpa using d
    | succ j ih =>
      have l := (y.odd_change _).mp ih
      have e : fromTick B n (2*(t+2*j+1+1)+3) a = q2 :=
        by_contra (fun m => l ((y.odd_change (t+2*j+1)).mpr m))
      rwa [show t+2*(j+1)=t+2*j+1+1 by omega]
  refine ⟨n+(2*t+3),fun j => ?_⟩
  rw [show n+(2*t+3)+4*j=n+(2*(t+2*j)+3) by omega]
  exact r _

lemma quarterBeat.not_fixed (q : quarterBeat B a N) (d : markRun R x B) (e : a ≠ x) :
    B N a ≠ B (N+10) a := by
  intro r
  have c := q 2
  have t := (d.sparse e c).2
  rw [show N+4*2+2=N+10 by omega,←r] at t
  exact t (by simpa using q 0)
end Frontier

end Xinghan.Plane
