import RimProbeForkCorner

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {a b c d i j : V} {L : V → V → Prop}

variable {e : S × S} {r w : S → Bool} {u v : S}

variable {P Q : V → Prop}


theorem branchBit.split (z : AroundEdge R S a b) (e : R a b) (h : x a = x b)
    (u : ∀ v, R a v → reachBit R (branchBit x a) b v = true → v = b)
    (t : R i j) (l : x i = x j)
    (q : reachBit R (branchBit x a) b i ≠ reachBit R (branchBit x a) b j) :
    i = a ∧ j = b ∨ i = b ∧ j = a := by
  have d := z.simple.diff _ _ e
  have f := branchBit.at_root (R:=R) d h
  by_cases m : i = a
  · subst i
    rw [f] at q
    exact .inl ⟨rfl,u _ t (by simpa using Ne.symm q)⟩
  by_cases n : j = a
  · subst j
    rw [f] at q
    exact .inr ⟨u _ (z.simple.back _ _ t) (by simpa using q),rfl⟩
  exact (q (reachBit.same z.simple t (by simp [branchBit,m,n,l]) ⟨h,d.symm⟩)).elim

end Frontier

end Xinghan.Plane
