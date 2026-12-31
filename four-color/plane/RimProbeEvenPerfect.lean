import RimProbeEvenTurns

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Fin.CommRing Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {r w : S → Bool} {e : S × S} {i j : D}

def auxSignal (c : Color) : Bit := if c = Color3 then 0 else 1

lemma auxSignal.positive : ∀ z, auxSignal (Pairing.paint true z) = 1 := by decide

lemma auxSignal.balanced : ∀ c d e : Color,
    c ≠ Color0 → d ≠ Color0 → e ≠ Color0 → addc e d = c →
      auxSignal c + auxSignal d + auxSignal e = 0 := by
  decide

omit [Fintype D] in
lemma auxSignal.even {b : D → Color} (h : Tait G b) : Marginal.EvenAt G (auxSignal ∘ b) :=
  fun i => auxSignal.balanced _ _ _ (h.positive i) (h.positive (G.node i))
    (h.positive (G.node (G.node i))) (h.balance i)

theorem auxSignal.integral (p : FlatPrint R S G k) (h : G.PlainCubic)
    {H : D → Bool} (a : Pairing.Cover G (p.mask r) H) :
    ∃ g : D → Bit, Marginal.constantFace G g ∧
      ∀ i, p.mask r i = true → g i + g (G.edge i) = 1 := by
  obtain ⟨w,t⟩ := a.sheet h p.draw.planar
  have v := a.tait t
  obtain ⟨g,c,l⟩ := Marginal.integrate_bits h p.draw.planar
    (fun i => congrArg auxSignal (v.crosses i)) (auxSignal.even v)
  refine ⟨g,c,?_⟩
  intro i b
  have j := l i
  change g i + g (G.edge i) = auxSignal (Pairing.paint (p.mask r i) (w i)) at j
  rwa [b,auxSignal.positive] at j

end Frontier

end Xinghan.Plane
