import RimProbeHub

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

variable {a b c d : Ink} {t u : List Ink}

variable {p q : Probe}

variable {F H : List Ink → Prop} {e z : Ink}

/-- Each witness below is a whole input row. -/
def spun (F : List Ink → Prop) (t : List Ink) := F (turn t)

def popped (F : List Ink → Prop) : List Ink → Prop
  | a :: c :: r => ∃ b, F (a :: b :: c :: r) ∧ a ≠ b ∧ b ≠ c
  | _ => False

def joined (F : List Ink → Prop) : List Ink → Prop
  | a :: r => ∃ b, F (a :: b :: a :: r) ∧ a ≠ b
  | _ => False

def changed (F : List Ink → Prop) : List Ink → Prop
  | a :: d :: c :: r => ∃ b, F (a :: b :: c :: r) ∧ a ≠ b ∧ b ≠ c ∧ b ≠ d
  | _ => False

lemma root_spin (h : Pass (spun F) p) : Pass F (.rotate p) := by
  obtain ⟨t,g,k⟩ := h
  exact ⟨_,g,t,k,rfl⟩

lemma root_pop (h : Pass (popped F) p) : Pass F (.ear p) := by
  obtain ⟨t,g,k⟩ := h
  obtain ⟨x,y,r,rfl⟩ := two_items k.sound.1
  obtain ⟨b,m,d,e⟩ := g
  exact ⟨_,m,x,b,y,r,rfl,d,e,k⟩

lemma root_join (h : Pass (joined F) p) : Pass F (.fold p) := by
  obtain ⟨t,g,k⟩ := h
  obtain ⟨x,y,r,rfl⟩ := two_items k.sound.1
  obtain ⟨b,m,d⟩ := g
  exact ⟨_,m,x,b,y::r,rfl,d,k⟩

lemma root_change (h : Pass (changed F) p) : Pass F (.swap p) := by
  obtain ⟨t,g,k⟩ := h
  obtain ⟨x,d,r,rfl⟩ := two_items k.sound.1
  cases r with
  | nil => exact g.elim
  | cons y s =>
    obtain ⟨b,m,i,j,l⟩ := g
    exact ⟨_,m,x,b,y,d,s,rfl,i,j,l,k⟩

def clean (F : List Ink → Prop) (t : List Ink) : Prop := F t ∧ proper t
def ready (F : List Ink → Prop) (n : ℕ) : Prop := ∃ t, clean F t ∧ t.length = n

def W5 (F : List Ink → Prop) (P : Ink → Ink → Ink → Ink → Ink → Prop) :=
  ∃ a b c d e, clean F [a,b,c,d,e] ∧ P a b c d e

structure Five (F : List Ink → Prop) : Prop where
  e0 : W5 F fun a _ c _ _ => a = c
  e1 : W5 F fun _ b _ d _ => b = d
  e2 : W5 F fun _ _ c _ e => c = e
  e3 : W5 F fun a _ _ d _ => d = a
  e4 : W5 F fun _ b _ _ e => e = b
  t0 : W5 F fun a _ c _ e => a ≠ c ∧ c ≠ e
  t1 : W5 F fun a b _ d _ => b ≠ d ∧ d ≠ a
  t2 : W5 F fun _ b c _ e => c ≠ e ∧ e ≠ b
  t3 : W5 F fun a _ c d _ => d ≠ a ∧ a ≠ c
  t4 : W5 F fun _ b _ d e => e ≠ b ∧ b ≠ d
  hub : W5 F fun a b c d e => room [a,b,c,d,e]

end Frontier

end Xinghan.Plane
