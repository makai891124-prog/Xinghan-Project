import RimProbePipeChange

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

/-- Move one unit of unmet demand inside U, keeping every edge
    with an endpoint outside U unchanged. -/
def canSend (G : Hypermap D) (f : D → ℤ) (U : Finset (Site G)) (i j : Site G) :=
  ∃ g : D → ℤ, UnitStream G g ∧
    (∀ d, sourceAt G d ∉ U ∨ targetAt G d ∉ U → g d = f d) ∧
    ∀ k, divergence G g k = divergence G f k + unitAt i k - unitAt j k

omit [Fintype D] in
lemma canSend.stay (p : UnitStream G f) (U : Finset (Site G)) (i : Site G) :
    canSend G f U i i :=
  ⟨f,p,fun _ _ => rfl,fun _ => by omega⟩

omit [Fintype D] in
lemma canSend.widen (p : canSend G f U i j) (a : U ⊆ W) :
    canSend G f W i j := by
  obtain ⟨g,d,k,c⟩ := p
  exact ⟨g,d,fun u m => k u (m.imp (mt (@a _)) (mt (@a _))),c⟩

lemma canSend.grow (h : G.PlainCubic) (p : canSend G f U i (sourceAt G e))
    (a : sourceAt G e ∈ U) (d : targetAt G e ∉ U) (c : f e < 1) :
    canSend G f (insert (targetAt G e) U) i (targetAt G e) := by
  obtain ⟨g,r,k,m⟩ := p
  have t := k e (.inr d)
  refine ⟨sendOne G g e,r.send h.plain (by omega),?_,?_⟩
  · intro j l
    rw [sendOne.off h.plain (Finset.mem_insert_of_mem a) (Finset.mem_insert_self _ _) g j l]
    apply k
    exact l.imp (fun v u => v (Finset.mem_insert_of_mem u)) (fun v u => v (Finset.mem_insert_of_mem u))
  intro j
  rw [sendOne.balance h.cubic,m]
  omega

end Frontier

end Xinghan.Plane
