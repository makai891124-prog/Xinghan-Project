import RimProbeWord

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


/-- Read from outside in. The base cases impose the last two or three colours.
    A turn transports the entire row, not just the next comparison. -/
inductive Probe where
  | pair
  | tri
  | rotate (p : Probe)
  | ear (p : Probe)
  | fold (p : Probe)
  | swap (p : Probe)

def Probe.size : Probe → ℕ
  | .pair => 2
  | .tri => 3
  | .rotate p => p.size
  | .ear p => p.size + 1
  | .fold p => p.size + 2
  | .swap p => p.size

def Simple : Probe → Prop
  | .pair | .tri => True
  | .rotate p | .ear p | .fold p => Simple p
  | .swap _ => False

def reads : Probe → List Ink → Prop
  | .pair, t => proper t ∧ t.length = 2
  | .tri, t => proper t ∧ t.length = 3
  | .rotate p, t => ∃ r, reads p r ∧ t = turn r
  | .ear p, t => ∃ a b c r, t = a :: b :: c :: r ∧ a ≠ b ∧ b ≠ c ∧ reads p (a :: c :: r)
  | .fold p, t => ∃ a b r, t = a :: b :: a :: r ∧ a ≠ b ∧ reads p (a :: r)
  | .swap p, t => ∃ a b c d r, t = a :: b :: c :: r ∧ a ≠ b ∧ b ≠ c ∧ b ≠ d ∧
      reads p (a :: d :: c :: r)

variable {a b c d : Ink} {t u : List Ink}

variable {p q : Probe}

theorem reads.sound (h : reads p t) : proper t ∧ t.length = p.size := by
  induction p generalizing t with
  | pair => exact h
  | tri => exact h
  | rotate p ih =>
    obtain ⟨r,k,rfl⟩ := h
    exact ⟨(proper_turn r).mpr (ih k).1,(turn_size r).trans (ih k).2⟩
  | ear p ih =>
    obtain ⟨x,y,z,r,rfl,a,b,k⟩ := h
    obtain ⟨d,e⟩ := ih k
    simp only [proper,links] at d
    exact ⟨⟨a,b,d.2⟩,congrArg Nat.succ e⟩
  | fold p ih =>
    obtain ⟨x,y,r,rfl,a,k⟩ := h
    obtain ⟨d,e⟩ := ih k
    exact ⟨⟨a,a.symm,d⟩,congrArg (· + 2) e⟩
  | swap p ih =>
    obtain ⟨x,y,z,d,r,rfl,a,b,_,k⟩ := h
    obtain ⟨j,e⟩ := ih k
    simp only [proper,links] at j
    exact ⟨⟨a,b,j.2.2⟩,e⟩

end Frontier

end Xinghan.Plane
