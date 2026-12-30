import RimProbeJointSquare

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {F G : V → Bool} {L : V → ℤ} {A : Fin 5 → V → Bool}

def changesAt (A : Fin 5 → V → Bool) (a b : V) (i : Fin 5) :=
  Bool.xor (A i a) (A i b)


def fourSteps (d : Fin 5 → Bool) :=
  (d 0 = true ∨ d 1 = true) ∧ (d 1 = true ∨ d 2 = true) ∧
  (d 2 = true ∨ d 3 = true) ∧ (d 3 = true ∨ d 4 = true)

def consecutiveBits (A : Fin 5 → V → Bool) (R : V → V → Prop) (x : V) :=
  ∀ a b, omitAt R x a b → fourSteps (changesAt A a b)

def fiveSigns (A : Fin 5 → V → Bool) (p : Fin 5 → V) :=
  ∀ i j, changesAt A (p j) (p (j+1)) i = decide (j ≠ 2*i)

def alternateEdge (d : Fin 5 → Bool) :=
  d 0 = false ∧ d 2 = false ∧ d 4 = false

lemma fourSteps.split {d : Fin 5 → Bool} (h : fourSteps d)
    (k : (d 0 ^^ d 1 ^^ d 2) = true) (l : (d 0 ^^ d 3 ^^ d 4) = true) :
    alternateEdge d ∨ (∀ i, d i = true) := by
  obtain ⟨a,b,c,e⟩ := h
  cases w : d 0 with
  | false =>
    have y := a.resolve_left (by simp [w])
    have t : d 2 = false := by simpa [w,y] using k
    have s := c.resolve_left (by simp [t])
    exact .inl ⟨w,t,by simpa [w,s] using l⟩
  | true =>
    have m : ∀ i j : Bool, (i = true ∨ j = true) →
        (true ^^ i ^^ j) = true → i = true ∧ j = true := by decide
    rw [w] at k l
    obtain ⟨x,y⟩ := m _ _ b k
    obtain ⟨u,v⟩ := m _ _ e l
    right
    intro i
    match i with
    | 0 => exact w
    | 1 => exact x
    | 2 => exact y
    | 3 => exact u
    | 4 => exact v

lemma steps_opposed {d r : Fin 5 → Bool} (h : fourSteps d) (g : fourSteps r)
    (o : ∀ i, d i ≠ r i) : alternateEdge d ∨ alternateEdge r := by
  have w : ∀ a b c e : Bool, (a = true ∨ b = true) → (c = true ∨ e = true) →
      a ≠ c → b ≠ e → a ≠ b := by decide
  have l : ∀ i j k : Bool, i ≠ j → j ≠ k → i = k := by decide
  have a := w _ _ _ _ h.1 g.1 (o 0) (o 1)
  have b := w _ _ _ _ h.2.1 g.2.1 (o 1) (o 2)
  have c := w _ _ _ _ h.2.2.1 g.2.2.1 (o 2) (o 3)
  have e := w _ _ _ _ h.2.2.2 g.2.2.2 (o 3) (o 4)
  have p := l _ _ _ a b
  have q := l _ _ _ c e
  cases y : d 0 with
  | false => exact .inl ⟨y,p.symm.trans y,q.symm.trans (p.symm.trans y)⟩
  | true =>
    have m (i : Fin 5) (t : d i = true) : r i = false :=
      Bool.eq_false_iff.mpr (fun s => o i (t.trans s.symm))
    exact .inr ⟨m 0 y,m 2 (p.symm.trans y),m 4 (q.symm.trans (p.symm.trans y))⟩
end Frontier

end Xinghan.Plane
