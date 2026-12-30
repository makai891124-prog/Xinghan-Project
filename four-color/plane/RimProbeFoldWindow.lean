import RimProbeFoldSeats

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {A D J K W : Stamp} {i j t : Time}
variable {s r : Bool} {n : ℕ}

/-- A missed window can contain no occurrence in its last slot.  Its
    middle and first slots need earlier retained marks. -/
lemma Thinning.window (d : Thinning A J) (k : ¬recent J (i+2)) :
    ¬A (i+4) ∧ (A (i+3) → J (i+1)) ∧ (A (i+2) → J i ∨ J (i+1)) := by
  have u : ¬J (i+2) := fun t => k (.inl t)
  have v : ¬J (i+3) := by
    rw [←plusStep]
    exact fun t => k (.inr (.inl t))
  refine ⟨?_,?_,fun f => (d.prior i f).imp_right fun h => h.resolve_right u⟩
  · rw [←plusFour]
    exact fun f => k (d.prior _ f)
  intro f
  rw [←plusThree] at f
  exact (d.prior _ f).resolve_right (fun t => by
    rw [two_ticks,plusThree] at t
    exact t.elim u v)

lemma Thinning.advance (d : SideMark A D)
    (a : Thinning A J) (b : Thinning D K)
    (p : ¬recent J (i+2)) (q : ¬recent K (i+2))
    (m : J (i+1)) : D (i+2) ∨ D (i+3) := by
  have u := d.soon _ (a.source _ m)
  have t : i+1+3 = i+4 := (by decide : ∀ i : Time, i+1+3=i+4) i
  rw [t,two_ticks] at u
  have v := u.resolve_left (a.window p).1
  unfold recent at v
  rw [plusStep,plusFour] at v
  exact v.imp_right fun h => h.resolve_right (b.window q).1
end Frontier

end Xinghan.Plane
