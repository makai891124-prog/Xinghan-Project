import RimProbePentCurrent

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

def fitsTogether (L Q : V → V → Prop) (p : Fin 5 → V) :=
  ∃ f g, Kempe.Proper L f ∧ Kempe.Proper Q g ∧ agreeOn (pentSet p) f g

theorem meet_pentagon (h : FiveBand L p) (v : FiveBand Q p)
    (d : Circulates (twinTrace L p) (loneTrace L p))
    (b : Circulates (twinTrace Q p) (loneTrace Q p))
    (a : ∀ i, freePivot L p i) (c : ∀ i, freePivot Q p i)
    (m : spareColour L p) (r : spareColour Q p) :
    fitsTogether L Q p := by
  rcases all_or_meet d b (pivot_rows h a) (pivot_rows v c) with ⟨i,k,w⟩|⟨i,k,w⟩|g|g
  · exact matching_trace h v k w
  · exact matching_trace h v k w
  · obtain ⟨i,k⟩ := spare_twin v r
    exact matching_trace h v (g i) k
  obtain ⟨i,k⟩ := spare_twin h m
  exact matching_trace h v k (g i)

variable [Fintype V]

/-- A separating pentagon cannot have at least two vertices on each side. -/
theorem MaximalNet.pentagon (z : MaximalNet R S) (h : FiveBand R p)
    (s : U ⊆ S \ pentSet p) (k : fence R U (pentSet p))
    (a : 2 ≤ U.card) (b : 2 ≤ (S \ (U ∪ pentSet p)).card) : False := by
  have u := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) a)
  have v := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) b)
  have t := z.toCriticalNet
  obtain ⟨far,back⟩ := opposite_part s u
  obtain ⟨x,_,Q,l⟩ := h.cap z s u v k
  obtain ⟨y,_,J,r⟩ := h.cap z far v back (complement_fence t k)
  obtain ⟨_,_,f,g,d⟩ := meet_pentagon l.rim r.rim l.current r.current
    (l.pivot t) (r.pivot t) (l.spare t s a) (r.spare t far b)
  exact glue_fence t k f g d

end Frontier

end Xinghan.Plane
