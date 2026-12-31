import RimProbeRiseFlow

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

variable {a d : D} {r : D → ℤ}


/-- An integer reading on the regions, nonincreasing at full edges. -/
structure crestOrder (G : Hypermap D) (f r : D → ℤ) : Prop where
  face : ∀ d, r (G.face d) = r d
  edge : ∀ d, f d = 1 → r (G.edge d) ≤ r d

omit [Fintype D] in
theorem crestOrder.same (u : crestOrder G f r) (a : G.cface e d) :
    r d = r e := by
  induction a with
  | refl => rfl
  | tail _ w ih => rw [←w,u.face,ih]

omit [Fintype D] in
theorem crestOrder.along (u : crestOrder G f r) (a : connect (crestStep G f) e d) :
    r d ≤ r e := by
  induction a with
  | refl => exact le_rfl
  | @tail v w _ l ih =>
    rcases l with t|⟨t,rfl⟩
    · exact le_trans (u.same t).le ih
    exact le_trans (u.edge _ t) ih

omit [Fintype D] in
theorem crestOrder.no_loop (u : crestOrder G f r) (m : r (G.edge e) < r e) :
    ¬crestLoop G f e := fun a => (not_lt.mpr (u.along a)) m

end Frontier

end Xinghan.Plane
