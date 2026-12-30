import RimProbePortTime

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}

/-- Vertices outside U with an edge into U. -/
def landing (R : V → V → Prop) (S U : Finset V) :=
  (S \ U).filter (fun v => (friends R U v).Nonempty)

def sharedLand (R : V → V → Prop) (S U : Finset V) :=
  (landing R S U).filter fun v => 2 ≤ (friends R U v).card

def leavingEdges (R : V → V → Prop) (S U : Finset V) :=
  ∑ v ∈ landing R S U, (friends R U v).card

lemma landing.mem : v ∈ landing R S U ↔ v ∈ S ∧ v ∉ U ∧ ∃ w ∈ U, R v w := by
  simp only [landing,Finset.mem_filter,Finset.mem_sdiff,Finset.Nonempty,friend_mem,
    and_assoc]

lemma landing.guards (z : CriticalNet R S) (U : Finset V) : fence R U (landing R S U) :=
  fun i a _ k e => landing.mem.mpr
    ⟨(z.names _ _ e).2,k,i,a,z.simple.back _ _ e⟩

lemma landing.first (d : U ⊆ S) : U ⊆ S \ landing R S U :=
  fun _ a => Finset.mem_sdiff.mpr ⟨d a,fun t => (landing.mem.mp t).2.1 a⟩

lemma landing.stays (i : x ∈ S)
    (h : x ∉ U) (v : ∀ a, R x a → a ∉ U) : x ∈ S \ (U ∪ landing R S U) := by
  refine Finset.mem_sdiff.mpr ⟨i,mt Finset.mem_union.mp (not_or.mpr ⟨h,?_⟩)⟩
  intro d
  obtain ⟨_,_,j,m,e⟩ := landing.mem.mp d
  exact v j e m

theorem landing.five [Fintype V] (z : MaximalNet R S)
    (d : U ⊆ S) (m : U.Nonempty) (w : (S \ (U ∪ landing R S U)).Nonempty) :
    5 ≤ (landing R S U).card := by
  by_contra! t
  exact z.five_connected (fun _ a => (landing.mem.mp a).1) (by omega)
    ⟨_,landing.first d,m,w,landing.guards z.toCriticalNet U⟩
end Frontier

end Xinghan.Plane
