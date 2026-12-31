import RimProbePipeSwap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Pairing
variable {D : Type} [Fintype D] {G : Hypermap D}
variable {f g : D → ℤ} {b : Site G → ℤ} {e : D}
variable {U W : Finset (Site G)} {i j k : Site G}

variable {s : Site G → Bool} {M H : D → Bool}

variable {u v : Site G}

def returningGate (G : Hypermap D) (f : D → ℤ) (e : D)
    (W : Finset (Site G)) : Prop :=
  targetAt G e ∈ W ∧ sourceAt G e ∉ W ∧
    ∀ d, sourceAt G d ∈ W → targetAt G d ∉ W → d ≠ G.edge e → f d = 1

theorem shortByOne.returning (h : G.PlainCubic)
    (a : shortByOne G f (signLoad s) (sourceAt G e) (targetAt G e))
    (p : s (sourceAt G e) = true) (q : s (targetAt G e) = false)
    (r : f e = 1)
    (m : ¬fitsCuts G (signLoad (turnPair s (sourceAt G e) (targetAt G e)))) :
    ∃ W, restCap G f W = 2 ∧ returningGate G f e W := by
  have l := mt (a.exchange h p q).mpr m
  push Not at l
  obtain ⟨W,d,b,t⟩ := l
  have u : targetAt G (G.edge e) ∉ W := by
    unfold targetAt
    rw [G.plain_eq h.plain]
    exact b
  have y := restCap.edge_le (e:=G.edge e) a.toUnitStream d u
  have z : 1 - f (G.edge e) = 2 := by rw [a.anti,r]; norm_num
  refine ⟨W,by omega,d,b,?_⟩
  exact restCap.single (e:=G.edge e) a.toUnitStream d u (by omega)

theorem oneBarrier.only (h : G.Plain) (a : UnitStream G f)
    (t : oneBarrier G f (sourceAt G e) (targetAt G e) U)
    (r : returningGate G f e W)
    (d : D) (l : sourceAt G d ∈ U \ W) (k : targetAt G d ∈ W \ U) :
    d = e := by
  obtain ⟨l,m⟩ := Finset.mem_sdiff.mp l
  obtain ⟨k,n⟩ := Finset.mem_sdiff.mp k
  have u : targetAt G (G.edge d) ∉ W := by
    unfold targetAt
    rw [G.plain_eq h]
    exact m
  by_contra w
  have q := r.2.2 (G.edge d) k u (fun y => w (G.edgeI y))
  rw [a.anti,t.2.2 d l n] at q
  omega

end Frontier

end Xinghan.Plane
