import RimProbeCutStuck

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable [Fintype V] {A B C : Finset (V → Bool)}

variable {e j : V × V}

def cutOnSide (x z : V → Bool) (a : Bool) (i : V) :=
  if x i = a then z i else false

omit [Fintype V] in
lemma cutOnSide.test (x z : V → Bool) (a : Bool) (i : V × V) (E : Finset (V × V)) :
    i ∈ interiorCut E x (cutOnSide x z a) ↔ i ∈ interiorCut E x z ∧ x i.1 = a := by
  rw [interiorCut.mem,interiorCut.mem]
  by_cases d : x i.1 = x i.2
  · by_cases b : x i.1 = a <;> simp [cutOnSide,←d,b]
  simp [d]

theorem cutRepair.side (u : ¬ (legalPanel E).Nonempty)
    (r : cutRepair E x e) (t : cutRepair E x j) :
    x e.1 = x j.1 := by
  by_contra a
  have d : j ≠ e := fun g => a (g ▸ rfl)
  obtain ⟨z,k⟩ := (r.move d).mp t
  apply r.no_single u (cutOnSide x z (x e.1))
  ext i
  rw [cutOnSide.test,k]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  grind

def orientCut (x : V → Bool) (e : V × V) (i : V) := x i ^^ x e.1

omit [Fintype V] in
lemma orientCut.same (x : V → Bool) (e : V × V) (i j : V) :
    orientCut x e i = orientCut x e j ↔ x i = x j := by
  exact (by decide : ∀ a b c : Bool, (a ^^ c) = (b ^^ c) ↔ a = b) _ _ _
end Frontier

end Xinghan.Plane
