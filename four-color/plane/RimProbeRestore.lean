import RimProbePattern

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}
variable {w₀ : Fin 10 → V}
variable {p : Fin 5 → V}
variable {f : V → Hue} {r : Fin 5 → Hue} {m : Hue}

lemma side_fits (z : Petals R x p w₀) (hr : Neighbours R)
    (q : petalsOK (f ∘ w₀) m r) (i : Fin 5) (e : R (p i) v) :
    insertCore f x p m r (p i) ≠ insertCore f x p m r v := by
  rw [insert_p z hr]
  obtain ⟨⟨a,b,c,d⟩,h⟩ := q i
  rcases (z.side i _).mp e with rfl|t
  · rw [insert_x]; exact a
  rcases t with rfl|rfl|rfl|rfl|rfl
  · rw [insert_p z hr]
    have b := (q (i-1)).2
    rw [sub_add_cancel] at b
    exact b.symm
  · rw [insert_p z hr];exact h
  · rw [insert_far (z.disjoint _)];exact b
  · rw [insert_far (z.disjoint _)];exact c
  · rw [insert_far (z.disjoint _)];exact d

lemma internal_fits (z : Petals R x p w₀) (hr : Neighbours R)
    (q : petalsOK (f ∘ w₀) m r) (t : v ∈ petalSet x p) (e : R v w) :
    insertCore f x p m r v ≠ insertCore f x p m r w := by
  rcases petal_mem.mp t with rfl|⟨i,rfl⟩
  · obtain ⟨i,rfl⟩ := (z.centre _).mp e
    rw [insert_x,insert_p z hr]
    exact (q i).1.1.symm
  exact side_fits z hr q _ e

theorem restore_all (z : Petals R x p w₀) (hr : Neighbours R)
    (q : petalsOK (f ∘ w₀) m r) (t : Kempe.Proper (outOf R (petalSet x p)) f) :
    Kempe.Proper R (insertCore f x p m r) := by
  intro i j e
  by_cases a : i ∈ petalSet x p
  · exact internal_fits z hr q a e
  by_cases b : j ∈ petalSet x p
  · exact (internal_fits z hr q b (hr.back _ _ e)).symm
  rw [insert_far a,insert_far b]
  exact t ⟨e,a,b⟩

variable [Fintype V]

/-- Exclude the wheel if its five outer joints are independent. -/
theorem no_free_petals (k : CriticalNet R S) (z : Petals R x p w₀)
    (a : freeSpots R w₀) : False := by
  obtain ⟨g,t,h⟩ := fill_surround k z.core (z.radial 0) (petals_have x p 0) z.surround a
  obtain ⟨m,r,q⟩ := fill_pattern h
  exact k.failure (palette_iff.mpr ⟨_,restore_all z k.simple q t⟩)

end Frontier

end Xinghan.Plane
