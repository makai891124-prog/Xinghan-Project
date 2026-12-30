import RimProbeWheelWires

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

variable {d : ℕ} [NeZero d] {u : Fin d → V}

theorem quarterBeat.at_wire
    (q : quarterBeat B a N) (g : recursTwenty x B) (z : a ≠ x)
    (l : ∀ i, u i ≠ x) (s : Bool × Bool × Fin d) :
    wireScore B N u s.2 ≤ acrossCount B (bothDirs a u s).1 (bothDirs a u s).2 := by
  have e (t : Bool × Fin d) :
      wireScore B N u t ≤ acrossCount B (fanWire a u t).1 (fanWire a u t).2 := by
    rcases t with ⟨_|_,i⟩
    · exact echoCost.count (N:=N) g (l i) (l (i+1))
    exact q.spoke_count g z (l i)
  unfold bothDirs
  split_ifs
  · rw [acrossCount.symm]
    exact e _
  exact e _

theorem FullFan.wheel_cost
    (h : FullFan R a u) (k : 3 ≤ d) (z : a ≠ x) (l : ∀ i, u i ≠ x)
    (q : quarterBeat B a N) (g : recursTwenty x B) (p : CriticalNet R S) :
    pitchTotal B N u + echoTotal B N u ≤ transferCount R x S B := by
  have s := h.two_dirs (fun i => p.simple.diff _ _ (h.spoke i)) k
  have e : (∑ t : Bool × Bool × Fin d, wireScore B N u t.2) ≤ directedAcross R x S B :=
    wheel_count_le (bothDirs a u) s (h.wire_mem p k z l) (q.at_wire g z l)
  rw [wireScore.sum] at e
  unfold transferCount
  omega

theorem FullFan.wheel_degree
    (h : FullFan R a u) (k : 3 ≤ d) (z : a ≠ x) (l : ∀ i, u i ≠ x)
    (q : quarterBeat B a N) (r : markRun R x B) (g : recursTwenty x B) (p : CriticalNet R S) :
    d ≤ transferCount R x S B :=
  (h.link_score k z l q r g).2.trans (h.wheel_cost k z l q g p)
end Frontier

end Xinghan.Plane
