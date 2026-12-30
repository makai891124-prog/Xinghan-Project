import RimProbeFoldTriangle

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {A D J K W : Stamp} {i j t : Time}
variable {s r : Bool} {n : ℕ}

lemma MarkTriangle.next_seat (d : MarkTriangle A D W) (e : alternatesAll A)
    (f : D i) : W (i+2) := by
  have y : A (i+1) := by_contra fun k => d.ba.apart _ f ((e i).mpr k)
  have z : A (i+3) := by rw [←plusThree]; exact (e.step _).mpr y
  obtain u|u := d.bc.soon i f
  · exact (d.ab.apart _ z u).elim
  rcases u with u|u|u
  · exact (d.ac.apart _ y u).elim
  · rwa [two_ticks] at u
  rw [plusThree] at u
  exact (d.ac.apart _ z u).elim

lemma MarkTriangle.turn (d : MarkTriangle A D W) : MarkTriangle A W D :=
  ⟨d.ac,d.ca,d.ab,d.ba,d.cb,d.bc⟩

lemma MarkTriangle.five_switches (d : MarkTriangle A D W) (e : alternatesAll A)
    (f : D i) : False := by
  have u := d.next_seat e f
  have v := d.turn.next_seat e u
  have w := d.next_seat e v
  have m := d.turn.next_seat e w
  have n := d.next_seat e m
  rw [(by decide : ∀ i : Time, i+2+2+2+2+2 = i) i] at n
  exact d.bc.apart _ f n

theorem MarkTriangle.picks (d : MarkTriangle A D W) : ∃ J, Thinning A J := by
  apply thinning_exists d.free
  by_contra! k
  have e : alternatesAll A := hits.adjacent d.free k.1 k.2
  rcases d.bc.touch 0 with (l|l|l)|(l|l|l)
  all_goals first | exact d.five_switches e l | exact d.turn.five_switches e l
end Frontier

end Xinghan.Plane
