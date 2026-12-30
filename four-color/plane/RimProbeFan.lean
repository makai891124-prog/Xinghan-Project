import RimProbeRich

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

variable {a b c d : Ink} {t u : List Ink}

variable {p q : Probe}

/-- After the first position, remove the remaining neighbours in order
    until the last triangle. -/
def fan : ℕ → Probe
  | 0 => .tri
  | k+1 => .ear (fan k)

lemma fan_size (n : ℕ) : (fan n).size = n+3 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fan,Probe.size,ih]

lemma fan_simple (n : ℕ) : Simple (fan n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ih

theorem fan_reads (n : ℕ) (a : Ink) (t : List Ink) :
    reads (fan n) (a :: t) ↔ t.length = n+2 ∧ proper (a :: t) ∧ a ∉ t := by
  constructor
  · intro k
    have e := k.sound
    rw [fan_size,List.length_cons] at e
    refine ⟨by omega,e.1,?_⟩
    clear e
    induction n generalizing t with
    | zero =>
      have d := k.sound.2
      rw [List.length_cons,fan_size] at d
      obtain ⟨b,c,rfl⟩ := List.length_eq_two.mp (by omega : t.length = 2)
      have j := k.sound.1
      simp only [proper,links] at j
      simp [j.1,j.2.2.symm]
    | succ n ih =>
      rw [fan] at k
      obtain ⟨x,y,z,r,q,i,_,l⟩ := k
      obtain ⟨rfl,rfl⟩ := List.cons.inj q
      rw [List.mem_cons,not_or]
      exact ⟨i,ih _ l⟩
  rintro ⟨e,j,f⟩
  induction n generalizing t with
  | zero => exact ⟨j,by simp [e]⟩
  | succ n ih =>
    rcases t with _|⟨b,_|⟨c,r⟩⟩
    · simp at e
    · simp at e
    simp only [proper,links] at j
    rw [fan]
    rw [List.mem_cons,not_or] at f
    have d := f.2
    refine ⟨a,b,c,r,rfl,j.1,j.2.1,ih _ ?_ ⟨fun p => d (List.mem_cons.mpr (Or.inl p)),j.2.2⟩ d⟩
    simp only [List.length_cons] at e ⊢
    omega

end Frontier

end Xinghan.Plane
