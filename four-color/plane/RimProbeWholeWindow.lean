import RimProbeLastStart

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {b : Bool} {w : I → Hue} {s : Bool → ℤ}
variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T : Tables V} {f : V → Hue}

variable {a d m : I} {L : I → Prop} {p : I → Bool}

/-- The two endpoints are protected. The interval is nonempty and lies
    in a single projected colour class. -/
structure InnerWindow (p : I → Bool) (a d : I) (U : Finset I) : Prop where
  some : U.Nonempty
  first : a ∉ U
  last : d ∉ U
  flat : ∀ ⦃i j⦄, i ∈ U → j ∈ U → p i = p j
  inside : ∀ ⦃i j k⦄, i < j → j < k → i ∈ U → k ∈ U → j ∈ U

def twoTurns (p : I → Bool) := ∃ i j k, i < j ∧ j < k ∧ p i ≠ p j ∧ p j ≠ p k

theorem whole_window [Fintype I] (z : DiskOrder P) (lo : ∀ w, a ≤ w) (hi : ∀ w, w ≤ d)
    (g : ∀ ⦃v w⦄, P v w → p v = p w) (t : twoTurns p) :
    ∃ U, InnerWindow p a d U ∧ whole P (· ∈ U) := by
  obtain ⟨i,j,k,l,r,b,c⟩ := t
  have h := internal_class z lo hi l r (fun e => b (g e)) (fun e => c (g e))
  obtain ⟨v,m,u,q⟩ := last_start z lo hi h
  let U := Finset.univ.filter (P v)
  have e (w) : w ∈ U ↔ P v w := by simp [U]
  refine ⟨U,⟨⟨v,(e v).mpr (z.eqv.refl v)⟩,mt (e a).mp m.1,mt (e d).mp m.2,?_,?_⟩,?_⟩
  · intro x y s t
    exact g (z.eqv.trans (z.eqv.symm ((e _).mp s)) ((e _).mp t))
  · intro x y w l r s t
    exact (e y).mpr (q (lt_of_le_of_lt (u x ((e _).mp s)) l) r ((e _).mp t))
  intro x y k s
  exact (e y).mpr (z.eqv.trans ((e _).mp s) k)

end Frontier

end Xinghan.Plane
