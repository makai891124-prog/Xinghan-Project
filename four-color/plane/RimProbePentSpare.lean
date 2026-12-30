import RimProbePentTrack

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

open Spin Canopy
variable {p : Fin 5 → V} {s r m : Fin 5} {Q : V → V → Prop}
variable {f g : V → Hue}

variable {a₀ b₀ : Fin 5 → Hue} {D : Fin 5 → Prop} {T : Tables V}

lemma outer_four (h : goodWord a₀) (s : Fin 5)
    (b : ¬spot a₀ (nxt s)) (c : ¬spot a₀ (nxt (nxt (nxt s))))
    (d : ¬spot a₀ (nxt (nxt (nxt (nxt s))))) :
    FourNames (a₀ s) (a₀ (nxt s)) (a₀ (nxt (nxt s))) (a₀ (nxt (nxt (nxt (nxt s))))) := by
  simp only [spot,nxt_cycle] at b c d
  exact ⟨h s,d,by simpa only [nxt_cycle] using (h (nxt (nxt (nxt (nxt s))))).symm,
    h (nxt s),Ne.symm c,b⟩

lemma some_spot (h : goodWord a₀) : ∃ i, spot a₀ i := by
  by_contra fail
  have a (i) : ¬spot a₀ i := fun g => fail ⟨i,g⟩
  rcases four_cover (outer_four h 0 (a _) (a _) (a _)) (a₀ 3) with e|e|e|e
  · exact a 2 e
  · exact a 0 e.symm
  · exact h 2 e.symm
  exact h 3 e

lemma next_spots (h : goodWord a₀) (u : spot a₀ s) (v : spot a₀ (nxt s)) :
    ∀ i, spot a₀ i ↔ twoSpots s i := by
  have r := spot_excludes h u
  have t := spot_excludes h v
  have q : ¬spot a₀ (nxt (nxt (nxt (nxt s)))) := by
    intro w
    have z := spot_excludes h w
    simp only [nxt_cycle] at z
    exact z v
  intro i
  constructor
  · intro g
    rcases around_five s i with e|e|e|e|e
    · exact .inl e
    · exact .inr e
    · exact (r (e ▸ g)).elim
    · exact (t (e ▸ g)).elim
    exact (q (e ▸ g)).elim
  rintro (rfl|rfl)
  · exact u
  exact v

theorem spare_twin (h : FiveBand L p) (m : spareColour L p) : ∃ i, twinTrace L p i := by
  obtain ⟨f,q,c,d⟩ := m
  have a := h.good q
  obtain ⟨s,b⟩ := some_spot a
  by_cases r : spot (f ∘ p) (nxt s)
  · exact ⟨_,f,q,next_spots a b r⟩
  let l := nxt (nxt (nxt (nxt s)))
  have t : nxt l = s := nxt_cycle s
  by_cases k : spot (f ∘ p) l
  · exact ⟨_,f,q,next_spots a k (t.symm ▸ b)⟩
  have w : ¬spot (f ∘ p) (nxt (nxt (nxt s))) := by
    intro u
    have e := spot_excludes a u
    rw [nxt_cycle] at e
    exact e b
  rcases four_cover (outer_four a s r w k) c with e|e|e|e <;> exact (d _ e).elim

end Frontier

end Xinghan.Plane
