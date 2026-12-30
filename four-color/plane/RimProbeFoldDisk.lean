import RimProbeFoldMap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}

def stampedSides (R : V → V → Prop) (x : V) (U₀ : V → Stamp) :=
  ∀ a b, omitAt R x a b → ∃ W, MarkTriangle (U₀ a) (U₀ b) W

def markedRim (p : Fin 5 → V) (U₀ : V → Stamp) :=
  ∀ i, U₀ (p i) = outer (tickSeat i)

theorem DiskSum.no_stamped (d : DiskSum R x p)
    (r : markedRim p U₀) (e : stampedSides R x U₀) : False := by
  let J := fun v => trimStamp (U₀ v)
  have m : ∀ v, v ≠ x → Sparse (J v) := fun _ _ => trimStamp.sparse _
  have n : ∀ a b, omitAt R x a b → Ten.Pair (J a) (J b) := by
    intro a b z
    obtain ⟨w,h⟩ := e _ _ z
    exact h.trim
  have o (i : Fin 5) : J (p i) = outer (tickSeat i) := by
    unfold J
    rw [r i,trimStamp.outside]
  let W := fun u v => winding (J u) (J v)
  have f : ∀ u v w, omitAt R x u v → omitAt R x v w → omitAt R x w u →
      faceLine W u v w = 0 :=
    fun _ _ _ i j k => face_zero ⟨m _ i.1,m _ j.1,m _ k.1,n _ _ i,n _ _ j,n _ _ k⟩
  have z := d.flow W (fun _ _ => integer_lift.skew _ _) f
  have w (i : Fin 5) : W (p i) (p (i+1)) = -2 := by
    unfold W
    rw [o,o,winding_reverse]
    exact congrArg Neg.neg (by simpa only [tickSeat_prev] using integer_lift.rim (tickSeat (i+1)))
  simp only [w] at z
  revert z
  decide

theorem FullFan.no_stamped (h : FullFan R x p) (z : MaximalNet R S)
    (r : markedRim p U₀) (e : stampedSides R x U₀) : False := by
  apply h.ban_stamps z (J:=fun v => trimStamp (U₀ v)) (fun _ _ => trimStamp.sparse _)
  · intro a b m
    obtain ⟨w,d⟩ := e _ _ m
    exact d.trim
  intro i
  rw [r i,trimStamp.outside]
end Frontier

end Xinghan.Plane
