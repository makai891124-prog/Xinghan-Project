import RimProbeScaleSix

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable {U W : Fin 5 → Finset V} {i j : Fin 5} {A D : Finset V}

variable {M : V → Fin 5 → Prop} {u : Fin 6 → V}

lemma forkAt.same_idx (h : forkAt M a i) (k : forkAt M a j) : i = j := by
  exact (by decide : ∀ i j : Fin 5, (i-1=j-1 ∨ i-1=j+1) →
    (i+1=j-1 ∨ i+1=j+1) → i=j) _ _ ((k _).mp h.left) ((k _).mp h.right)

theorem EvenTape.uncovered (t : EvenTape R x p M B) (z : CriticalNet R S)
    (f : fullFork M R x a) (g : FullFan R a u) (w : ∀ b, R a b → b ≠ x) :
    ∃ b, R a b ∧ ¬∃ i, forkAt M b i := by
  by_contra m
  have e (i) : ∃ j, forkAt M (u i) j :=
    Classical.byContradiction fun r => m ⟨u i,g.spoke i,r⟩
  choose k h using e
  have l : Surjective k := by
    intro i
    obtain ⟨b,r,m⟩ := f.2.2 i
    obtain ⟨j,rfl⟩ := g.full _ (r.elim (fun v => v.2.2) (fun v => z.simple.back _ _ v.2.2))
    exact ⟨j,(h j).same_idx m⟩
  exact rimNext.six_block l (fun i => (h i).step (h (i+1))
    (t.separate ⟨w _ (g.spoke _),w _ (g.spoke _),g.next_six _⟩))

theorem EvenTape.moves_thrice (t : EvenTape R x p M B)
    (f : fullFork M R x a) (e : R a b) (w : b ≠ x)
    (h : ¬∃ i, forkAt M b i) :
    ∃ k : Fin 5, ∀ i : Fin 5, i ≠ k → i ≠ k+1 → hitsAgain B i.val b := by
  have u : ∃ j, ∀ r, M b r → r=j := by
    by_cases l : lit M b
    · obtain ⟨j,c⟩ := (t.spaced w).centre l
      have y := c.resolve_right (fun s => h ⟨_,s⟩)
      exact ⟨j,fun r e => (y r).mp e⟩
    exact ⟨0,fun i d => (l ⟨i,d⟩).elim⟩
  obtain ⟨j,v⟩ := u
  refine ⟨j-2,fun i a b => ?_⟩
  rw [t.next_to f (.inl ⟨f.1,w,e⟩),halfHour.succ,halfHour.of_val]
  rintro (s|s)
  · exact b ((by decide : ∀ i j : Fin 5, i+1=j → i=j-2+1) _ _ (v _ s))
  exact a ((by decide : ∀ i j : Fin 5, i+1+1=j → i=j-2) _ _ (v _ s))
end Frontier

end Xinghan.Plane
