import RimProbeRisePair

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

variable {r : Fin 5 → V}

def freeSpoke (R : V → V → Prop) (x : S) : Prop :=
  ∃ y z t, soloPaint R z x y ∧ soloPaint R t x y ∧
    ¬connect (forceArc R z t) x y

lemma freeSpoke.colour (m : Neighbours R) (s : CoversNames R S)
    (a : freeSpoke R x) : CanUse R Quad := by
  obtain ⟨y,z,t,b,c,q⟩ := a
  have n : ¬crossedAll R z t x y x y :=
    fun h => q (h _ _ (.inl rfl) (.inr rfl))
  obtain ⟨l,_,d⟩ := (twinChoice.iff m b c).mpr n
  exact (arcPorts.palette m s).mp ⟨_,legalPanel.mem.mpr d⟩

theorem FullFan.splice_iff (h : FullFan R x.val r) (m : Neighbours R)
    (s : CoversNames R S) : freeSpoke R x ↔ CanUse R Quad :=
  ⟨freeSpoke.colour m s,h.single_gap m s⟩

def SpliceGoal : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V),
    Neighbours R → Drawn R → CoversNames R S →
    ∀ (x : S) (r : Fin 5 → V), FullFan R x.val r → freeSpoke R x

theorem splice_iff : SpliceGoal ↔ SignGoal := by
  constructor
  · intro g
    apply signs_of_remaining
    intro V _ R S z _ _ _
    obtain ⟨x,a,k⟩ := critical_five z.toCriticalNet
    obtain ⟨r,q⟩ := z.fan a k
    exact z.failure ((g R S z.simple z.drawn z.names ⟨x,a⟩ r q).colour z.simple z.names)
  intro p V _ R S m d s x r h
  exact (FullFan.splice_iff (x:=x) h m s).mpr (colours_of_signs p m d)

theorem real_plane_of_splice (t : SpliceGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (splice_iff.mp t)

end Frontier

end Xinghan.Plane
