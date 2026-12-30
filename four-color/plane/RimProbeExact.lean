import RimProbeTests

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

variable {a b c d : Ink} {t u : List Ink}

variable {p q : Probe}

variable {F H : List Ink → Prop} {e z : Ink}

lemma Simple.legal (k : Simple p) : Legal p := by
  induction p with
  | pair | tri => trivial
  | rotate p ih | ear p ih | fold p ih => exact ih k
  | swap => exact k.elim

theorem eleven (k : Elementary F 5) (w : Pass F (hub 2)) : Five F := by
  constructor
  · exact k.diag
  · exact k.spin.spin.spin.spin.diag.shift.shift.shift.shift
  · exact k.spin.spin.spin.diag.shift.shift.shift
  · exact k.spin.spin.diag.shift.shift
  · exact k.spin.diag.shift
  · exact k.fanPair
  · exact k.spin.spin.spin.spin.fanPair.shift.shift.shift.shift
  · exact k.spin.spin.spin.fanPair.shift.shift.shift
  · exact k.spin.spin.fanPair.shift.shift
  · exact k.spin.fanPair.shift
  obtain ⟨t,j,u⟩ := w
  obtain ⟨l,v,y⟩ := (hub_iff 2 t).mp u
  obtain ⟨a,b,c,d,e,rfl⟩ := five_items l
  exact ⟨a,b,c,d,e,⟨j,v⟩,y⟩

def Covers (F : List Ink → Prop) (n : ℕ) :=
  ∀ p, Legal p → p.size = n → Pass F p

theorem five_exact (F : List Ink → Prop) :
    Covers F 5 ↔ Elementary F 5 ∧ Pass F (hub 2) := by
  constructor
  · intro k
    exact ⟨fun _ i e => k _ i.legal e,
      k (hub 2) (by simp [hub,offset,fan,Legal,Probe.size]) (hub_size 2)⟩
  rintro ⟨k,w⟩ p i e
  exact five_pass (eleven k w) i e

theorem covers_iff_five (F : List Ink → Prop) : Covers F 5 ↔ Five F :=
  ⟨fun k => eleven ((five_exact F).mp k).1 ((five_exact F).mp k).2,
   fun k _ i e => five_pass k i e⟩

end Frontier

end Xinghan.Plane
