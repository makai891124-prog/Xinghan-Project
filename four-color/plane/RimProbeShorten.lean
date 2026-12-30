import RimProbeChange

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

variable {a b c d : Ink} {t u : List Ink}

variable {p q : Probe}

variable {F H : List Ink → Prop} {e z : Ink}

lemma spin_word (h : clean F (turn t)) : clean (spun F) t :=
  ⟨h.1,(proper_turn _).mp h.2⟩

theorem Five.spin (q : Five F) : Five (spun F) := by
  constructor
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.e4
    exact ⟨e,a,b,c,d,spin_word (t:=[e,a,b,c,d]) h,k⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.e0
    exact ⟨e,a,b,c,d,spin_word (t:=[e,a,b,c,d]) h,k⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.e1
    exact ⟨e,a,b,c,d,spin_word (t:=[e,a,b,c,d]) h,k⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.e2
    exact ⟨e,a,b,c,d,spin_word (t:=[e,a,b,c,d]) h,k⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.e3
    exact ⟨e,a,b,c,d,spin_word (t:=[e,a,b,c,d]) h,k⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.t4
    exact ⟨e,a,b,c,d,spin_word (t:=[e,a,b,c,d]) h,k⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.t0
    exact ⟨e,a,b,c,d,spin_word (t:=[e,a,b,c,d]) h,k⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.t1
    exact ⟨e,a,b,c,d,spin_word (t:=[e,a,b,c,d]) h,k⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.t2
    exact ⟨e,a,b,c,d,spin_word (t:=[e,a,b,c,d]) h,k⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.t3
    exact ⟨e,a,b,c,d,spin_word (t:=[e,a,b,c,d]) h,k⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.hub
    exact ⟨e,a,b,c,d,spin_word (t:=[e,a,b,c,d]) h,by
      obtain ⟨x,y⟩ := k
      simp only [List.mem_cons,not_or] at y
      exact ⟨x,by simp [y.1,y.2.1,y.2.2.1,y.2.2.2.1,y.2.2.2.2.1]⟩⟩

def W4 (F : List Ink → Prop) (P : Ink → Ink → Ink → Ink → Prop) :=
  ∃ a b c d, clean F [a,b,c,d] ∧ P a b c d

structure Four (F : List Ink → Prop) : Prop where
  e0 : W4 F fun a _ c _ => a = c
  e1 : W4 F fun _ b _ d => b = d
  t0 : W4 F fun a _ c _ => a ≠ c
  t1 : W4 F fun _ b _ d => b ≠ d

lemma pop_word (h : clean F (a::b::c::t)) (i : a ≠ c) : clean (popped F) (a::c::t) :=
  ⟨⟨b,h.1,h.2.1,h.2.2.1⟩,i,h.2.2.2⟩

lemma join_word (h : clean F (a::b::a::t)) : clean (joined F) (a::t) :=
  ⟨⟨b,h.1,h.2.1⟩,h.2.2.2⟩

theorem Five.pop (q : Five F) : Four (popped F) := by
  constructor
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.e3
    subst d
    exact ⟨a,c,a,e,pop_word h h.2.2.2.1.symm,rfl⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.e2
    subst e
    exact ⟨a,c,d,c,pop_word h h.2.2.2.2.2.symm,rfl⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.t3
    exact ⟨a,c,d,e,pop_word h k.2,k.1.symm⟩
  · obtain ⟨a,b,c,d,e,h,k⟩ := q.t0
    exact ⟨a,c,d,e,pop_word h k.1,k.2⟩

theorem Five.join (q : Five F) : ready (joined F) 3 := by
  obtain ⟨a,b,c,d,e,h,k⟩ := q.e0
  subst c
  exact ⟨_,join_word h,rfl⟩

end Frontier

end Xinghan.Plane
