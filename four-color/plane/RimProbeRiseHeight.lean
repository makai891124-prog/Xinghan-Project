import RimProbeRiseUp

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


def crestHeight (G : Hypermap D) (f : D → ℤ) (e d : D) : ℤ :=
  if connect (crestStep G f) (G.edge e) d then 0 else 1

omit [Fintype D] in
lemma crestHeight.bounds (G : Hypermap D) (f : D → ℤ) (e d : D) :
    0 ≤ crestHeight G f e d ∧ crestHeight G f e d ≤ 1 := by
  unfold crestHeight
  split <;> omega

omit [Fintype D] in
lemma crestHeight.along (f : D → ℤ) (e : D) (t : crestStep G f a d) :
    crestHeight G f e d ≤ crestHeight G f e a := by
  unfold crestHeight
  by_cases l : connect (crestStep G f) (G.edge e) a
  · simp only [ite_eq_left l,ite_eq_left (connect_trans l (connect_of_rel t)),le_refl]
  rw [ite_eq_right l]
  split <;> omega

theorem crestHeight.mono (G : Hypermap D) (f : D → ℤ) (e : D) :
    crestOrder G f (crestHeight G f e) := by
  constructor
  · intro x
    have a : G.cface x (G.face x) := fconnect1 _ _
    exact le_antisymm (along _ _ (.inl a)) (along _ _ (.inl (G.cfaceC.mp a)))
  intro x a
  exact along _ _ (.inr ⟨a,rfl⟩)

omit [Fintype D] in
lemma crestHeight.drop (a : ¬crestLoop G f e) :
    crestHeight G f e (G.edge e) = 0 ∧ crestHeight G f e e = 1 :=
  ⟨ite_eq_left (connect_refl _),ite_eq_right a⟩

end Frontier

end Xinghan.Plane
