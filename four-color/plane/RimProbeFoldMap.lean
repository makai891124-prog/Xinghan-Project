import RimProbeFoldRound

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {A D J K W : Stamp} {i j t : Time}
variable {s r : Bool} {n : ℕ}

def trimStamp (A : Stamp) : Stamp :=
  if Sparse A then A else if h : ∃ J, Thinning A J then choose h else fun _ => False

lemma trimStamp.fixed (e : Sparse A) : trimStamp A = A := by
  simp [trimStamp,e]

lemma trimStamp.sparse (A : Stamp) : Sparse (trimStamp A) := by
  unfold trimStamp
  split_ifs with h k
  · exact h
  · exact (choose_spec k).spaced
  exact fun _ t => t.elim

lemma trimStamp.thin (e : ∃ J, Thinning A J) : Thinning A (trimStamp A) := by
  unfold trimStamp
  split_ifs with h
  · exact ⟨fun _ t => t,h,fun _ t => .inr (.inr t)⟩
  · exact choose_spec e

theorem MarkTriangle.trim (d : MarkTriangle A D W) :
    Ten.Pair (trimStamp A) (trimStamp D) :=
  d.round (trimStamp.thin d.picks) (trimStamp.thin d.swap.picks)

lemma trimStamp.outside (i : Fin 5) : trimStamp (outer (tickSeat i)) = outer (tickSeat i) := by
  apply trimStamp.fixed
  unfold Ten.Sparse
  match i with
  | 0 | 1 | 2 | 3 | 4 => unfold tickSeat; simp only [five_vals,Ten.outer]; decide
end Frontier

end Xinghan.Plane
