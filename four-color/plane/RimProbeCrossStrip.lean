import RimProbeCrossEuler

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable {U W J : Finset V}

variable {l r₀ : Hue}

def crossOnly (R : V → V → Prop) (z : V → Bool) (a b : V) := R a b ∧ z a ≠ z b

theorem cross_simple (h : Neighbours R) (z : V → Bool) : Neighbours (crossOnly R z) :=
  ⟨fun _ _ t => ⟨h.back _ _ t.1,t.2.symm⟩,fun _ _ t => h.diff _ _ t.1⟩

theorem cross_no_three (R : V → V → Prop) (z : V → Bool) : NoTriple (crossOnly R z) := by
  rintro i j k ⟨_,a⟩ ⟨_,b⟩ ⟨_,c⟩
  exact (by decide : ∀ i j k : Bool, i ≠ j → j ≠ k → k ≠ i → False) _ _ _ a b c

def placeTrue (x : V) (f : V → Hue) := fun v => if v = x then true else (f v).1

theorem FullFan.cross_three (h : FullFan R x p) (z : CriticalNet R S)
    (t : f ∘ p = lockB) :
    3 ≤ (friends (crossOnly R (placeTrue x f)) (S.erase x) x).card := by
  let U := friends (crossOnly R (placeTrue x f)) (S.erase x) x
  have o (i) (e : (lockB i).1 = false) : p i ∈ U := by
    have l := h.spoke i
    have n := (z.simple.diff _ _ l).symm
    have a : f (p i) = lockB i := congrFun t i
    exact friend_mem.mpr ⟨Finset.mem_erase.mpr ⟨n,(z.names _ _ l).2⟩,l,
      by simp [placeTrue,n,a,e]⟩
  have c : ({p 0,p 1,p 3} : Finset V) ⊆ U := by
    intro v m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl <;> exact o _ rfl
  have b : ({p 0,p 1,p 3} : Finset V).card = 3 := by simp [h.inj.eq_iff]
  rw [← b]
  exact Finset.card_le_card c

end Frontier

end Xinghan.Plane
