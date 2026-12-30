import RimProbeFan

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

variable {a b c d : Ink} {t u : List Ink}

variable {p q : Probe}

def offset : ℕ → Probe → Probe
  | 0, p => p
  | n+1, p => offset n (.rotate p)

lemma reads_end (p : Probe) (a : Ink) (t : List Ink) :
    reads (.rotate p) (t ++ [a]) ↔ reads p (a :: t) := by
  constructor
  · rintro ⟨r,h,e⟩
    cases r with
    | nil => simp [turn] at e
    | cons b s =>
      rw [turn] at e
      have w : a = b := by
        simpa using congrArg List.getLast? e
      subst b
      have y := List.append_cancel_right e
      exact y.symm ▸ h
  intro h
  exact ⟨_,h,rfl⟩

lemma reads_offset (p : Probe) (t u : List Ink) :
    reads (offset t.length p) (u ++ t) ↔ reads p (t ++ u) := by
  induction t generalizing p u with
  | nil => simp [offset]
  | cons a t ih =>
    rw [List.length_cons,offset]
    have v := ih (.rotate p) (u ++ [a])
    rw [←List.append_assoc t u,reads_end,List.append_assoc] at v
    exact v

lemma offset_size (n : ℕ) (p : Probe) : (offset n p).size = p.size := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [offset,ih,Probe.size]

def hub (n : ℕ) := Probe.swap (offset (n+2) (fan n))

lemma hub_size (n : ℕ) : (hub n).size = n+3 := by
  rw [hub,Probe.size,offset_size,fan_size]

lemma center_fan (p : Probe) (a : Ink) (t : List Ink) :
    reads (offset t.length p) (a :: t) ↔ reads p (turn (a :: t)) :=
  reads_offset p t [a]

end Frontier

end Xinghan.Plane
