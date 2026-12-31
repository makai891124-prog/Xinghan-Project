import RimProbePipeFace

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

/-- Construct the total load from two alternating edges at each site. -/
def pairDrive (G : Hypermap D) (s : Site G → Bool) (M : D → Bool) (x : D) : ℤ :=
  if M x then 0 else poleWeight (s (sourceAt G x))

theorem pairDrive.bounded (a : Cover G M (sameEnds G s)) :
    UnitStream G (pairDrive G s M) := by
  constructor
  · intro x
    have p := a.sub x
    change (if M (G.edge x) then 0 else poleWeight (s (targetAt G x))) =
      -(if M x then 0 else poleWeight (s (sourceAt G x)))
    rw [a.matchG.both]
    unfold sameEnds at p
    cases t : M x
    · rw [t] at p
      generalize s (sourceAt G x) = b at p ⊢
      generalize s (targetAt G x) = c at p ⊢
      cases b <;> cases c <;> first | rfl | decide | simp at p
    simp
  intro x
  unfold pairDrive poleWeight
  split_ifs <;> norm_num

theorem pairDrive.exact (p : Perfect G M) (s : Site G → Bool) (i : Site G) :
    divergence G (pairDrive G s M) i = signLoad s i := by
  simp only [divergence,pairDrive,sourceAt,same_site,at_site,signLoad]
  rcases p.one (atSite G i) with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] <;> simp [two_mul]

end Frontier

end Xinghan.Plane
