import JoinOddFoot

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical

namespace Pairing

variable {D : Type} {G : Hypermap D}
variable {M H z s : D → Bool} {a : D → Color}

open Fin.CommRing
variable {f g u v a₁ b₁ : D → Bit} {x y : D}

variable [Fintype D]

variable {r t w : D → Bit}


theorem OddTest.three_spokes (h : G.PlainCubic) (hp : G.PlanarBridgeless)
    (a : OddTest G r) : 3 ≤ borderSize G (footprint G r) := by
  obtain ⟨k,v⟩ := start_five hp h.plain
  exact three_out h (flow_gradient h v) (a.odd_foot h)

theorem one_missed (h : G.PlainCubic) (hp : G.PlanarBridgeless)
    (n : ¬ G.FourColorable) (p : Perfect G M) :
    ∃ r, OddTest G r ∧ ¬ hits G M r ∧ Odd (footprint G r).ncard ∧
      3 ≤ borderSize G (footprint G r) ∧
      ∀ x, exiting G (footprint G r) x → M x = true := by
  have k : ¬ EvenBlocks G M :=
    fun d => n ((mate_iff h hp.planar).mpr ⟨M,p,d⟩)
  rw [blocks_all h.plain M] at k
  obtain ⟨r,u⟩ := not_forall.mp k
  obtain ⟨v,d⟩ := not_imp.mp u
  exact ⟨r,v,d,v.odd_foot h,v.three_spokes h hp,v.saturated h p d⟩

theorem avoid_saturation (h : G.PlainCubic) (hp : G.PlanarBridgeless)
    (p : Perfect G M) (v : ∀ U : Set (Site G), Odd U.ncard →
      ∃ x, exiting G U x ∧ M x = false) : G.FourColorable := by
  by_contra n
  obtain ⟨r,_,_,o,_,k⟩ := one_missed h hp n p
  obtain ⟨x,j,d⟩ := v _ o
  exact Bool.noConfusion (d.symm.trans (k x j))

end Pairing

end Xinghan.Plane
