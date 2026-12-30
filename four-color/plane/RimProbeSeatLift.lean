import RimProbeSeatGap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

lemma seatTurn.shift (k i j : Fin 5) :
    seatTurn (i-k) (j-k) = seatTurn i j := by
  unfold seatTurn
  simp only [Fin.val_sub]
  omega

lemma seatTurn.two_long (l : i ≠ k) (r : j ≠ k) (z : j = i+1 ∨ j = i-1) :
    seatTurn i j = longVal k j - longVal k i := by
  rw [← seatTurn.shift k]
  have h : j-k = (i-k)+1 ∨ j-k = (i-k)-1 :=
    z.imp (fun q => by rw [q,add_sub_right_comm]) (fun q => by rw [q,sub_right_comm])
  exact (by decide : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → (j = i+1 ∨ j = i-1) →
    seatTurn i j = (2*(j.val : ℤ)-5)-(2*(i.val : ℤ)-5)) (i-k) (j-k)
    (sub_ne_zero.mpr l) (sub_ne_zero.mpr r) h

lemma seatTurn.mixed (r : j ≠ k) (z : i = j+2 ∨ i = j-2) :
    seatTurn i j = longVal k j - shortVal k i := by
  rw [← seatTurn.shift k]
  have h : i-k = (j-k)+2 ∨ i-k = (j-k)-2 :=
    z.imp (fun q => by rw [q,add_sub_right_comm]) (fun q => by rw [q,sub_right_comm])
  exact (by decide : ∀ i j : Fin 5, j ≠ 0 → (i = j+2 ∨ i = j-2) →
    seatTurn i j = (2*(j.val : ℤ)-5)-(2*((i+2).val : ℤ)-4)) (i-k) (j-k)
    (sub_ne_zero.mpr r) h

theorem faceMarks.root_turn (f : faceMarks M a b c) (n : ¬lit M a)
    (u : markedAt M b (g b)) (v : markedAt M c (g c))
    (r : ¬forkAt M b k) (s : ¬forkAt M c k) :
    seatTurn (g b) (g c) = rootVal M g k c - rootVal M g k b := by
  rcases u with t|t <;> rcases v with l|l
  · exact (f.one_fork n t l).elim
  · rw [t.root,l.root]
    exact seatTurn.mixed (l.off s) (f.mixed n t l)
  · rw [seatTurn.skew,t.root,l.root,seatTurn.mixed (t.off r) (f.flip.roll.roll.mixed n l t)]
    omega
  rw [t.root,l.root]
  exact seatTurn.two_long (t.off r) (l.off s) (f.bc.both t l)
end Frontier

end Xinghan.Plane
