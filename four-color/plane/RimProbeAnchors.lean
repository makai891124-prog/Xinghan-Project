import RimProbeGather

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}
variable {w₀ : Fin 10 → V}

def evenSpots (w : Fin 10 → V) : Finset V := {w 0,w 2,w 4,w 6,w 8}

def freeSpots (R : V → V → Prop) (w : Fin 10 → V) :=
  ∀ i ∈ evenSpots w, ∀ j ∈ evenSpots w, ¬R i j

lemma even_hit (z : Surrounds R K w₀) : ∀ i ∈ evenSpots w₀, seesCore R K i := by
  intro i t
  simp only [evenSpots,Finset.mem_insert,Finset.mem_singleton] at t
  rcases t with rfl|rfl|rfl|rfl|rfl
  · exact z.spoke 0
  · exact z.spoke 2
  · exact z.spoke 4
  · exact z.spoke 6
  · exact z.spoke 8

variable [Fintype V]

/-- No exterior colour and no path separation are supplied. -/
theorem fill_surround (z : CriticalNet R S) (p : JoinedCore R x K)
    (e : R x y) (t : y ∈ K) (q : Surrounds R K w₀) (a : freeSpots R w₀) :
    ∃ g, Kempe.Proper (outOf R K) g ∧ FillTen (g ∘ w₀) := by
  obtain ⟨f,m,b,j⟩ := outside_same z p e t (even_hit q) a
  have start : anchors (f ∘ w₀) b := by
    exact ⟨j _ (show w₀ 0 ∈ evenSpots w₀ by simp [evenSpots]),
      j _ (show w₀ 2 ∈ evenSpots w₀ by simp [evenSpots]),
      j _ (show w₀ 4 ∈ evenSpots w₀ by simp [evenSpots]),
      j _ (show w₀ 6 ∈ evenSpots w₀ by simp [evenSpots]),
      j _ (show w₀ 8 ∈ evenSpots w₀ by simp [evenSpots])⟩
  obtain ⟨g,_,s,r⟩ := anchored_rim (q.arc z.simple z.drawn p) m start
  exact ⟨g,s,r⟩

end Frontier

end Xinghan.Plane
