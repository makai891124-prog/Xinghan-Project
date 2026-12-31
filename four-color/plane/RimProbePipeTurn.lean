import RimProbePipePlug

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

def hueIndex (x : Hue) : ℤ :=
  2 * (if x.1 then 1 else 0) + (if x.2 then 1 else 0)

/-- Center a nonzero residue mod 4 at 2, and give a missing edge zero. -/
def hueStep (x y : Hue) : ℤ :=
  if x = y then 0 else (hueIndex y - hueIndex x) % 4 - 2

lemma hueStep.back : ∀ x y, hueStep y x = -hueStep x y := by decide

lemma hueStep.upper : ∀ x y, hueStep x y ≤ 1 := by decide

lemma hueStep.dead : ∀ x, hueStep x x = 0 := by decide

lemma hueStep.live : ∀ x y z, x ≠ y → y ≠ z → z ≠ x →
    hueStep x y + hueStep z x + hueStep y z = 2 ∨
    hueStep x y + hueStep z x + hueStep y z = -2 := by decide

def FlatPrint.current (p : FlatPrint R S G k) (z : S → Hue) (d : D) :=
  hueStep (z (p.tag d)) (z (p.tag (G.edge d)))

theorem FlatPrint.stream (p : FlatPrint R S G k) (z : S → Hue) :
    UnitStream G (p.current z) :=
  ⟨fun d => by rw [FlatPrint.current,p.draw.flip]; exact hueStep.back _ _,
    fun _ => hueStep.upper _ _⟩

end Frontier

end Xinghan.Plane
