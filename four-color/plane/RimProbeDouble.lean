import RimProbeOrbit

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {u : Fin 6 → V}

variable {R : V → V → Prop} {f g : V → Hue}

def sideHit (u : Fin 6 → V) (b : Bool) (v : V) : Prop :=
  match b with
  | false => v = u 5 ∨ v = u 0 ∨ v = u 1 ∨ v = u 2
  | true => v = u 2 ∨ v = u 3 ∨ v = u 4 ∨ v = u 5

/-- Add adjacent vertices, one above each of the two length-three paths. -/
def putTwo (R : V → V → Prop) (u : Fin 6 → V) : Bool ⊕ V → Bool ⊕ V → Prop
  | .inr v,.inr w => R v w
  | .inl b,.inl c => b ≠ c
  | .inl b,.inr v => sideHit u b v
  | .inr v,.inl b => sideHit u b v

def writeBoth (f : V → Hue) (x y : Hue) : Bool ⊕ V → Hue
  | .inr v => f v
  | .inl false => x
  | .inl true => y

lemma fits {x y : Hue} (a : gap (f ∘ u) x y) (b : Bool) (v : V) (e : sideHit u b v) :
    writeBoth f x y (.inl b) ≠ f v := by
  obtain ⟨_,w0,w1,w2,w3,t0,t1,t2,t3⟩ := a
  cases b
  · rcases e with rfl|rfl|rfl|rfl
    · exact w0
    · exact w1
    · exact w2
    · exact w3
  · rcases e with rfl|rfl|rfl|rfl
    · exact t0
    · exact t1
    · exact t2
    · exact t3

theorem fill {x y : Hue} (p : Kempe.Proper R f) (a : gap (f ∘ u) x y) :
    Kempe.Proper (putTwo R u) (writeBoth f x y) := by
  rintro (b|v) (c|w) e
  · cases b <;> cases c
    · exact (e rfl).elim
    · exact a.1
    · exact a.1.symm
    · exact (e rfl).elim
  · exact fits a _ _ e
  · exact (fits a _ _ e).symm
  · exact p e

theorem cut_both {l : Bool ⊕ V → Hue} (p : Kempe.Proper (putTwo R u) l) :
    Kempe.Proper R (l ∘ Sum.inr) ∧
    gap ((l ∘ Sum.inr) ∘ u) (l (.inl false)) (l (.inl true)) := by
  have side (b : Bool) (v : V) (e : sideHit u b v) : l (.inl b) ≠ l (.inr v) := p e
  exact ⟨fun i j e => p (show putTwo R u (.inr i) (.inr j) from e),p (show
    putTwo R u (.inl false) (.inl true) from Bool.false_ne_true),
    side false _ (.inl rfl),side false _ (.inr (.inl rfl)),
    side false _ (.inr (.inr (.inl rfl))),side false _ (.inr (.inr (.inr rfl))),
    side true _ (.inl rfl),side true _ (.inr (.inl rfl)),
    side true _ (.inr (.inr (.inl rfl))),side true _ (.inr (.inr (.inr rfl)))⟩

theorem two_iff (R : V → V → Prop) (u : Fin 6 → V) :
    (∃ l : Bool ⊕ V → Hue, Kempe.Proper (putTwo R u) l) ↔
      ∃ f : V → Hue, Kempe.Proper R f ∧ ∃ x y, gap (f ∘ u) x y := by
  constructor
  · rintro ⟨l,p⟩
    exact ⟨_,(cut_both p).1,_,_,(cut_both p).2⟩
  · rintro ⟨f,p,x,y,a⟩
    exact ⟨_,fill p a⟩

end Frontier

end Xinghan.Plane
