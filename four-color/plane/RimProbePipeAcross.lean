import RimProbePipeMark

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

theorem FlatPrint.read_flow (p : FlatPrint R S G k) (h : G.Cubic)
    (z : S → Hue) (d : D) :
    let x := z (p.tag d)
    let y := z (p.tag (G.edge d))
    let a := z (p.tag (G.node d))
    divergence G (p.current z) (sourceAt G d) =
      hueStep x y + hueStep a x + hueStep y a := by
  dsimp only
  rw [divergence.flag h]
  simp only [FlatPrint.current,p.back,p.corner h]

theorem FlatPrint.zero (p : FlatPrint R S G k) (h : G.Cubic)
    (r : z (p.tag d) = z (p.tag (G.edge d))) :
    divergence G (p.current z) (sourceAt G d) = 0 := by
  rw [p.read_flow h,r,hueStep.dead,hueStep.back (z (p.tag (G.edge d))) (z (p.tag (G.node d)))]
  ring

theorem FlatPrint.steady (p : FlatPrint R S G k) (h : G.Cubic)
    (r : ∀ a, sourceAt G a = sourceAt G d → z (p.tag a) ≠ z (p.tag (G.edge a))) :
    divergence G (p.current z) (sourceAt G d) = 2 ∨
      divergence G (p.current z) (sourceAt G d) = -2 := by
  have t := r (G.node d) (same_site G d)
  have l := r (G.node (G.node d)) ((same_site G _).trans (same_site G _))
  rw [p.back] at t
  rw [p.back,p.corner h] at l
  rw [p.read_flow h]
  exact hueStep.live _ _ _ (r _ rfl) l t

end Frontier

end Xinghan.Plane
