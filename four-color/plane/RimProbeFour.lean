import RimProbeShorten

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

variable {a b c d : Ink} {t u : List Ink}

variable {p q : Probe}

variable {F H : List Ink → Prop} {e z : Ink}

theorem Four.spin (q : Four F) : Four (spun F) := by
  constructor
  · obtain ⟨a,b,c,d,h,k⟩ := q.e1
    exact ⟨d,a,b,c,spin_word (t:=[d,a,b,c]) h,k.symm⟩
  · obtain ⟨a,b,c,d,h,k⟩ := q.e0
    exact ⟨d,a,b,c,spin_word (t:=[d,a,b,c]) h,k⟩
  · obtain ⟨a,b,c,d,h,k⟩ := q.t1
    exact ⟨d,a,b,c,spin_word (t:=[d,a,b,c]) h,k.symm⟩
  · obtain ⟨a,b,c,d,h,k⟩ := q.t0
    exact ⟨d,a,b,c,spin_word (t:=[d,a,b,c]) h,k⟩

theorem Four.change (q : Four F) : Four (changed F) := by
  constructor
  · obtain ⟨a,b,c,d,h,k⟩ := q.e0
    obtain ⟨x,g⟩ := bud h
    exact ⟨a,x,c,d,g,k⟩
  · obtain ⟨a,b,c,d,h,k⟩ := q.t1
    exact ⟨a,d,c,d,replace_ink h h.2.2.2.2.symm h.2.2.2.1.symm k,rfl⟩
  · obtain ⟨a,b,c,d,h,k⟩ := q.t0
    obtain ⟨x,g⟩ := bud h
    exact ⟨a,x,c,d,g,k⟩
  · obtain ⟨a,b,c,d,h,k⟩ := q.e1
    subst d
    obtain ⟨x,u,v,w⟩ := spare a c b
    exact ⟨a,x,c,b,replace_ink h u v w.symm,w⟩

lemma Four.join (q : Four F) : ready (joined F) 2 := by
  obtain ⟨a,b,c,d,h,k⟩ := q.e0
  subst c
  exact ⟨_,join_word h,rfl⟩

lemma Four.pop (q : Four F) : ready (popped F) 3 := by
  obtain ⟨a,b,c,d,h,k⟩ := q.t0
  exact ⟨_,pop_word h k,rfl⟩

lemma small_turn (k : ready F 3) : ready (spun F) 3 := by
  obtain ⟨t,h,j⟩ := k
  obtain ⟨a,b,r,rfl⟩ := two_items h.2
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (by simpa using j : r.length = 1)
  exact ⟨_,spin_word (t:=[c,a,b]) h,rfl⟩

lemma small_change (k : ready F 3) : ready (changed F) 3 := by
  obtain ⟨t,h,j⟩ := k
  obtain ⟨a,b,r,rfl⟩ := two_items h.2
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (by simpa using j : r.length = 1)
  obtain ⟨x,g⟩ := bud h
  exact ⟨_,g,rfl⟩

lemma small_pop (k : ready F 3) : ready (popped F) 2 := by
  obtain ⟨t,h,j⟩ := k
  obtain ⟨a,b,r,rfl⟩ := two_items h.2
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (by simpa using j : r.length = 1)
  exact ⟨_,pop_word h h.2.2.2.symm,rfl⟩

end Frontier

end Xinghan.Plane
