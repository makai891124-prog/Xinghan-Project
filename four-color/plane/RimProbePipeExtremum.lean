import RimProbePipeWitness

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

theorem shortByOne.minimum (h : G.PlainCubic) (a : shortByOne G f b i j)
    (t : ¬ fitsCuts G b) (p : bestDemand G b g) :
    missedDemand G b g = 1 := by
  obtain ⟨U,k⟩ := p.upper_cut h
  obtain ⟨W,q⟩ := not_not.mp (mt (a.pass h).mpr t)
  have v := p.1.lower_cut h b W
  have u := a.full h q
  have l := a.upper h U
  omega

omit [Fintype D] in
theorem oneBarrier.nested (a : oneBarrier G f i j U) (k : oneBarrier G f i j W) :
    oneBarrier G f i j (U ∩ W) ∧ oneBarrier G f i j (U ∪ W) := by
  refine ⟨⟨Finset.mem_inter.mpr ⟨a.1,k.1⟩,fun q => a.2.1 (Finset.mem_inter.mp q).1,?_⟩,
    ⟨Finset.mem_union_left _ a.1,fun q => (Finset.mem_union.mp q).elim a.2.1 k.2.1,?_⟩⟩
  · intro x u p
    obtain ⟨m,n⟩ := Finset.mem_inter.mp u
    by_cases b : targetAt G x ∈ U
    · exact k.2.2 x n (fun e => p (Finset.mem_inter.mpr ⟨b,e⟩))
    exact a.2.2 x m b
  intro x u p
  rcases Finset.mem_union.mp u with d|d
  · exact a.2.2 x d (fun e => p (Finset.mem_union_left _ e))
  exact k.2.2 x d (fun e => p (Finset.mem_union_right _ e))

end Frontier

end Xinghan.Plane
