import RimProbeRisePaint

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

lemma forceArc.back (m : Neighbours R) (a : forceArc R z t i j) :
    forceArc R t z j i := ⟨m.back _ _ a.1,a.2.symm⟩

theorem forceArc.reverse (m : Neighbours R) (a : connect (forceArc R z t) i j) :
    connect (forceArc R t z) j i := by
  induction a with
  | refl => exact connect_refl _
  | tail _ q ih => exact connect_trans (connect_of_rel (q.back m)) ih

theorem CriticalNet.every_step (m : CriticalNet R S) (b : soloPaint R z x y)
    (h : Injective σ) :
    connect (stepPaint R z σ) x y ∧ connect (stepPaint R z σ) y x :=
  ⟨CriticalNet.all_arcs m b (b.rename h) x y (.inl rfl) (.inr rfl),
    CriticalNet.all_arcs m b (b.rename h) y x (.inr rfl) (.inl rfl)⟩

theorem copyOn.transfer (m : Neighbours R)
    (b : soloPaint R z x y) (c : soloPaint R t u v)
    (q : keepsArcs R z t U) (s : U x)
    (f : crossedAll R z t x y u v) : soloPaint R (copyOn z t U) u v := by
  refine ⟨c.link,?_,fun _ _ a r => (copyOn.fault m b c q s a r).2.2⟩
  have a := q.path s (f x u (.inl rfl) (.inl rfl))
  have d := q.path s (f x v (.inl rfl) (.inr rfl))
  rw [in_set a,in_set d,c.equal]

end Frontier

end Xinghan.Plane
