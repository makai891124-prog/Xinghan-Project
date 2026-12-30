import RimProbeTurn

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

variable {a b c d : Ink} {t u : List Ink}

variable {p q : Probe}

/-- One replacement and a fan test check exactly whether a colour is missing. -/
theorem hub_iff (n : ℕ) (t : List Ink) :
    reads (hub n) t ↔ t.length = n + 3 ∧ proper t ∧ room t := by
  constructor
  · intro h
    obtain ⟨e,l⟩ := h.sound
    rw [hub_size] at l
    refine ⟨l,e,?_⟩
    obtain ⟨a,b,c,d,r,rfl,_,_,j,w⟩ := h
    have k : (d::c::r).length = n+2 := by simp only [List.length_cons] at l ⊢; omega
    rw [←k,center_fan,turn,List.cons_append,fan_reads] at w
    have f := w.2.2
    refine ⟨d,?_⟩
    simp only [List.mem_append,List.mem_cons,not_or] at f
    simp only [List.mem_cons,not_or]
    exact ⟨f.2.1,j.symm,f.1⟩
  rintro ⟨e,h,d,j⟩
  rcases t with _|⟨a,_|⟨b,_|⟨c,r⟩⟩⟩
  · simp at e
  · simp at e
  · simp at e
  have k : (d::c::r).length = n+2 := by simp only [List.length_cons] at e ⊢; omega
  simp only [proper,links] at h
  simp only [List.mem_cons,not_or] at j
  refine ⟨a,b,c,d,r,rfl,h.1,h.2.1,Ne.symm j.2.1,?_⟩
  rw [←k,center_fan,turn,List.cons_append,fan_reads]
  refine ⟨by simp at k ⊢; omega,?_,?_⟩
  · apply (proper_turn (a::d::c::r)).mpr
    exact ⟨Ne.symm j.1,j.2.2.1,h.2.2⟩
  simp only [List.mem_append,List.mem_cons,not_or]
  exact ⟨j.2.2,j.1,by simp⟩

def Pass (F : List Ink → Prop) (p : Probe) :=
  ∃ t, F t ∧ reads p t

def Elementary (F : List Ink → Prop) (n : ℕ) :=
  ∀ p : Probe, Simple p → p.size = n → Pass F p

theorem lost_colour (n : ℕ) (e : 2 ≤ n) :
    Elementary (every (n+3)) (n+3) ∧ ¬ Pass (every (n+3)) (hub n) := by
  refine ⟨fun _ i k => rich_all (by omega) i k,?_⟩
  rintro ⟨t,s,a⟩
  exact s.2.2 ((hub_iff n t).mp a).2.2

end Frontier

end Xinghan.Plane
