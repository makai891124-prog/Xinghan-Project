import RimProbeWeaveWrap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}

variable {d₁ d₂ : S → Hue} {W : S → Prop} {F H B : Finset S}

variable {T : Prop} {P : S ⊕ S → Prop} {p₀ p₁ : S ⊕ S}

/-- Count only actual horizontal steps on the original graph. -/
def traceClock (R : V → V → Prop) (z t : S → Hue) (σ : Hue → Hue)
    (i j : S) (n : ℕ) :=
  Relation.ReflTransGen (fun a b : S × ℕ =>
    traceEdge R z t σ a.1 b.1 ∧ b.2 = a.2 + 1) (i,0) (j,n)

theorem sheetArc.read_walk (h : noPass z t x u σ)
    (d : connect (sheetArc R z t x y u v σ F False) p₀ p₁) :
    ∃ n : ℕ, traceClock R z t σ (floorSite p₀) (floorSite p₁) n ∧
      σ^[n] (readsAt z t p₀) = readsAt z t p₁ := by
  induction d with
  | refl => exact ⟨0,.refl,rfl⟩
  | @tail i j _ e ih =>
    obtain ⟨n,k,g⟩ := ih
    rcases e.project h with ⟨q,r,_⟩|⟨q,r,_⟩
    · exact ⟨n+1,.tail k ⟨q,rfl⟩,by rw [Function.iterate_succ_apply',g,r]⟩
    exact ⟨n,by rw [←q];exact k,g.trans r⟩

theorem closestSolo.period (m : CriticalNet R S) (p : closestSolo R z t x y u v)
    (a : z x ≠ t u) (g : Injective σ) (h : noPass z t x u σ)
    (d : z i ≠ t i) (b : σ (z i) = t i) :
    ∃ n : ℕ, traceClock R z t σ i i (n+1) ∧ σ^[n] (z i) = z i := by
  obtain ⟨n,k,l⟩ := sheetArc.read_walk h (p.cross_no_ties m a g d b)
  change σ^[n] (z i) = t i at l
  cases n with
  | zero => exact False.elim (d l)
  | succ n =>
    rw [Function.iterate_succ_apply'] at l
    exact ⟨n,k,g (l.trans b.symm)⟩
end Frontier

end Xinghan.Plane
