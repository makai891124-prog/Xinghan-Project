import RimProbeCutTurn

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {a b c d i j : V} {L : V → V → Prop}

theorem singleError.control [Fintype V] (z : MaximalNet R S) (g : cutMaxOn R S x)
    (p : singleError (asGraph z.simple) a b (shadeHue x y))
    {c d : V} (l : c ≠ d) (u : aroundPair R S a b = {c,d}) (v w : Bool) :
    ∃ r, singleError (asGraph z.simple) a b (shadeHue x r) ∧
      r a = y a ∧ r c = v ∧ r d = w := by
  have e : R a b := p.1
  have h : x a = x b := congrArg Prod.fst p.2.1
  have m : c ∈ aroundPair R S a b := by simp [u]
  have n : d ∈ aroundPair R S a b := by simp [u]
  obtain ⟨⟨_,ac⟩,bc⟩ := aroundPair.mem.mp m
  obtain ⟨⟨_,ad⟩,bd⟩ := aroundPair.mem.mp n
  have yc := cutMaxOn.opposite (z.site e) e h g m
  have yd := cutMaxOn.opposite (z.site e) e h g n
  obtain ⟨f,k,t,i,_⟩ := singleError.put z.toCriticalNet ⟨e,ac,ad,bc,bd⟩ l p yc v
  obtain ⟨r,s,a₁,d₁,c₁⟩ := singleError.put z.toCriticalNet
    ⟨e,ad,ac,bd,bc⟩ l.symm k yd w
  exact ⟨r,s,a₁.trans t,c₁.trans i,d₁⟩

lemma cutMaxOn.bit : ∀ x y u v : Bool, x ≠ u → y ≠ v → (x ^^ y) = (u ^^ v) := by decide
end Frontier

end Xinghan.Plane
