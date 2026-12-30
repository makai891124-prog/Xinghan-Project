import RimProbeSafe

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

variable {a b c d : Ink} {t u : List Ink}

variable {p q : Probe}

variable {F H : List Ink → Prop} {e z : Ink}

lemma four_items {r : List Ink} (k : r.length = 4) : ∃ a b c d, r = [a,b,c,d] := by
  rcases r with _|⟨a,_|⟨b,r⟩⟩
  · simp at k
  · simp at k
  obtain ⟨c,d,rfl⟩ := List.length_eq_two.mp (by simpa using k : r.length = 2)
  exact ⟨a,b,c,d,rfl⟩

lemma five_items {r : List Ink} (k : r.length = 5) : ∃ a b c d e, r = [a,b,c,d,e] := by
  rcases r with _|⟨a,r⟩
  · simp at k
  obtain ⟨b,c,d,e,rfl⟩ := four_items (by simpa using k : r.length = 4)
  exact ⟨a,b,c,d,e,rfl⟩

lemma Elementary.spin (k : Elementary F 5) : Elementary (spun F) 5 := by
  intro p h e
  obtain ⟨t,g,r,j,rfl⟩ := k (.rotate p) h e
  exact ⟨r,g,j⟩

lemma Elementary.diag (k : Elementary F 5) :
    W5 F (fun a _ c _ _ => a = c) := by
  obtain ⟨t,g,j⟩ := k (.fold .tri) (by trivial) rfl
  have e := j.sound.1
  obtain ⟨a,b,r,rfl,i,q⟩ := j
  obtain ⟨d,f,rfl⟩ := List.length_eq_two.mp
    (by simpa [Probe.size] using q.sound.2 : r.length = 2)
  exact ⟨a,b,a,d,f,⟨g,e⟩,rfl⟩

lemma Elementary.fanPair (k : Elementary F 5) :
    W5 F (fun a _ c _ e => a ≠ c ∧ c ≠ e) := by
  obtain ⟨t,g,j⟩ := k (.ear (.rotate (.ear .tri))) (by trivial) rfl
  have e := j.sound.1
  obtain ⟨a,b,c,r,rfl,_,_,v⟩ := j
  obtain ⟨d,f,rfl⟩ := List.length_eq_two.mp
    (by simpa [Probe.size] using v.sound.2 : r.length = 2)
  have u := v.sound.1
  have w : reads (.ear .tri) [f,a,c,d] := (reads_end _ f [a,c,d]).mp v
  obtain ⟨x,y,z,s,h,_,_,l⟩ := w
  simp only [List.cons.injEq] at h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := h
  exact ⟨a,b,c,d,f,⟨g,e⟩,u.1,l.sound.1.1.symm⟩

lemma W5.shift {P : Ink → Ink → Ink → Ink → Ink → Prop}
    (k : W5 (spun F) P) : W5 F fun a b c d e => P e a b c d := by
  obtain ⟨a,b,c,d,e,h,w⟩ := k
  exact ⟨b,c,d,e,a,⟨h.1,(proper_turn _).mpr h.2⟩,w⟩

end Frontier

end Xinghan.Plane
