import RimProbeImages

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

variable {a b c d : Ink} {t u : List Ink}

variable {p q : Probe}

variable {F H : List Ink → Prop} {e z : Ink}

lemma replace_ink (h : clean F (a::b::c::t)) (u : a ≠ z) (v : z ≠ c)
    (w : b ≠ z) : clean (changed F) (a::z::c::t) :=
  ⟨⟨b,h.1,h.2.1,h.2.2.1,w⟩,u,v,h.2.2.2⟩

lemma bud (h : clean F (a::b::c::t)) : ∃ x, clean (changed F) (a::x::c::t) := by
  obtain ⟨x,u,v,w⟩ := spare a c b
  exact ⟨x,replace_ink h u v w.symm⟩

theorem Five.change (q : Five F) : Five (changed F) := by
  constructor
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.e0
    obtain ⟨x,g⟩ := bud h
    exact ⟨a,x,c,d,e,g,k⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.t1
    have j := h.2.2.2.1
    exact ⟨a,d,c,d,e,replace_ink h k.2.symm j.symm k.1,rfl⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.e2
    obtain ⟨x,g⟩ := bud h
    exact ⟨a,x,c,d,e,g,k⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.e3
    obtain ⟨x,g⟩ := bud h
    exact ⟨a,x,c,d,e,g,k⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.t2
    exact ⟨a,e,c,d,e,replace_ink h h.2.2.2.2.2.symm k.1.symm k.2.symm,rfl⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.t0
    obtain ⟨x,g⟩ := bud h
    exact ⟨a,x,c,d,e,g,k⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.e1
    obtain ⟨x,u,v,w⟩ := spare a c b
    exact ⟨a,x,c,d,e,replace_ink h u v w.symm,k ▸ w,k ▸ h.2.1.symm⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.e4
    obtain ⟨x,u,v,w⟩ := spare a c b
    subst e
    exact ⟨a,x,c,d,b,replace_ink h u v w.symm,h.2.2.1.symm,w.symm⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.t3
    obtain ⟨x,g⟩ := bud h
    exact ⟨a,x,c,d,e,g,k⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.hub
    obtain ⟨x,y⟩ := k
    simp only [List.mem_cons,not_or] at y
    exact ⟨a,x,c,d,e,replace_ink h (Ne.symm y.1) y.2.2.1 (Ne.symm y.2.1),
      Ne.symm y.2.2.2.2.1,y.2.2.2.1⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.e0
    subst c
    obtain ⟨x,j,l⟩ : ∃ x : Ink, (x = d ∨ x = e) ∧ x ≠ b := by
      by_cases g : d = b
      · exact ⟨e,Or.inr rfl,g ▸ h.2.2.2.2.1.symm⟩
      exact ⟨d,Or.inl rfl,g⟩
    have m : a ≠ x := by
      rcases j with q|q
      · exact q.symm ▸ h.2.2.2.1
      exact q.symm ▸ h.2.2.2.2.2.symm
    refine ⟨a,x,a,d,e,replace_ink h m m.symm l.symm,?_⟩
    obtain ⟨w,f,g,i⟩ := spare a d e
    have r : w ≠ x := fun y => by rcases j with j|j <;> grind
    exact ⟨w,by simp [f.symm,g,i,r]⟩

end Frontier

end Xinghan.Plane
