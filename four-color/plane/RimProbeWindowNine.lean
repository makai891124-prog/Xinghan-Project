import RimProbeWindowAccess

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 9 → V}

/-- In digit notation this is 010210231. Keep the low bit. -/
def nineSample : Fin 9 → Hue
  | 0 => q0
  | 1 => q1
  | 2 => q0
  | 3 => q2
  | 4 => q1
  | 5 => q0
  | 6 => q2
  | 7 => q3
  | 8 => q1

theorem nine_turns : twoTurns (lane true ∘ nineSample) :=
  ⟨0,1,2,by decide,by decide,by decide,by decide⟩

theorem nine_bound [Fintype V] (z : diskOrderOn E u) (m : Flexible E T) :
    weightAt u T nineSample ≤
      ((T.filter (fun f => windowPeer true 0 8 nineSample (f ∘ u))).card:ℤ) :=
  window_bound z m true (by decide) (by decide) nine_turns

theorem nine_forbidden [Fintype V] (z : diskOrderOn E u) (m : Flexible E T)
    (pos : 0 < weightAt u T nineSample)
    (absent : ∀ U, InnerWindow (lane true ∘ nineSample) 0 8 U →
      weightAt u T (untilAt true (· ∈ U) nineSample) = 0) : False := by
  have k := lt_of_lt_of_le pos (nine_bound z m)
  obtain ⟨f,r⟩ := Finset.card_pos.mp (Int.natCast_pos.mp k)
  obtain ⟨v,U,c,q⟩ := Finset.mem_filter.mp r
  have h : 0 < weightAt u T (untilAt true (· ∈ U) nineSample) :=
    by
      rw [weightAt,Int.natCast_pos,Finset.card_pos]
      exact ⟨f,by simp only [Finset.mem_filter,v,q,and_self]⟩
  exact (ne_of_gt h) (absent U c)

end Frontier

end Xinghan.Plane
