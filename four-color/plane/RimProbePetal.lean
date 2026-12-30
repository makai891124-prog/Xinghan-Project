import RimProbeAnchors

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

def petalSet (x : V) (p : Fin 5 → V) := insert x (Finset.univ.image p)

def evenIdx (i : Fin 5) : Fin 10 := ⟨2*i.val,by omega⟩
def oddIdx (i : Fin 5) : Fin 10 := ⟨2*i.val+1,by omega⟩

def onSide (p : Fin 5 → V) (u : Fin 10 → V) (i : Fin 5) (v : V) :=
  v = p (i-1) ∨ v = p (i+1) ∨ v = u (evenIdx i) ∨ v = u (oddIdx i) ∨
    v = u (evenIdx (i+1))

/-- All incidences at the six inner vertices. No condition on paths in the exterior. -/
structure Petals (R : V → V → Prop) (x : V) (p : Fin 5 → V) (u : Fin 10 → V) : Prop where
  inside : Injective p
  outside : Injective u
  disjoint : ∀ i, u i ∉ petalSet x p
  centre : ∀ v, R x v ↔ ∃ i, p i = v
  side : ∀ i v, R (p i) v ↔ v = x ∨ onSide p u i v
  step : ∀ {i j : Fin 10}, i.val + 1 = j.val → R (u i) (u j)
  close : R (u 9) (u 0)

lemma petal_mem : v ∈ petalSet x p ↔ v = x ∨ ∃ i, p i = v := by
  simp [petalSet]

lemma Petals.radial (h : Petals R x p w₀) (i : Fin 5) : R x (p i) :=
  (h.centre _).mpr ⟨i,rfl⟩

lemma petals_have (x : V) (p : Fin 5 → V) (i : Fin 5) : p i ∈ petalSet x p :=
  petal_mem.mpr (.inr ⟨i,rfl⟩)

lemma Petals.core (h : Petals R x p w₀) : JoinedCore R x (petalSet x p) := by
  have v : x ∈ petalSet x p := petal_mem.mpr (.inl rfl)
  refine ⟨v,?_⟩
  intro t r
  rcases petal_mem.mp r with rfl|⟨i,rfl⟩
  · exact connect_refl _
  exact connect_of_rel ⟨h.radial i,v,petals_have x p i⟩

lemma Petals.surround (h : Petals R x p w₀) : Surrounds R (petalSet x p) w₀ := by
  refine ⟨h.outside,h.disjoint,?_,h.step,?_⟩
  · intro j
    let i : Fin 5 := ⟨j.val/2,by omega⟩
    refine ⟨p i,petals_have x p i,(h.side _ _).mpr (.inr ?_)⟩
    have r : j = evenIdx i ∨ j = oddIdx i := by
      have a : j.val = 2 * (j.val/2) ∨ j.val = 2 * (j.val/2) + 1 := by omega
      exact a.imp (fun t => Fin.ext t) (fun t => Fin.ext t)
    exact .inr (.inr (r.imp (congrArg w₀) (fun v => .inl (congrArg w₀ v))))
  intro i j e f
  have v : i = 9 := by omega
  have r : j = 0 := by omega
  rw [v,r]; exact h.close

end Frontier

end Xinghan.Plane
