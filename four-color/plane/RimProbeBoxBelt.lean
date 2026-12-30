import RimProbeBoxRise

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {I : Type} {s : I → I}

abbrev Belt (I : Type) := Bool ⊕ (I × Fin 3)

def northPeg : Belt I := .inl false
def southPeg : Belt I := .inl true
def upperPeg (i : I) : Belt I := .inr (i,0)
def leftPeg (i : I) : Belt I := .inr (i,1)
def rightPeg (i : I) : Belt I := .inr (i,2)

def beltGate (s : I → I) (i : I) : Fin 5 → Belt I
  | 0 => northPeg
  | 1 => upperPeg i
  | 2 => leftPeg i
  | 3 => rightPeg i
  | _ => upperPeg (s i)

def beltEdge (s : I → I) (i : I) : Fin 7 → Belt I × Belt I
  | 0 => (northPeg,upperPeg i)
  | 1 => (upperPeg i,leftPeg i)
  | 2 => (leftPeg i,rightPeg i)
  | 3 => (rightPeg i,upperPeg (s i))
  | 4 => (rightPeg i,leftPeg (s i))
  | 5 => (leftPeg i,southPeg)
  | _ => (rightPeg i,southPeg)

def readPeg : Belt I × Belt I → Option (I × Fin 7)
  | (.inl _, .inr (i,_)) => some (i,0)
  | (.inr (i,0), .inr _) => some (i,1)
  | (.inr (i,1), .inr _) => some (i,2)
  | (.inr (i,_), .inr (_,0)) => some (i,3)
  | (.inr (i,_), .inr _) => some (i,4)
  | (.inr (i,1), .inl _) => some (i,5)
  | (.inr (i,_), .inl _) => some (i,6)
  | _ => none

lemma belt_slots (P : Fin 7 → Prop) (t : P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6) :
    ∀ j, P j := by
  intro j
  have k : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 :=
    (by decide : ∀ j : Fin 7, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) j
  obtain ⟨a,b,c,d,e,f,g⟩ := t
  rcases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

lemma beltEdge.inverse (s : I → I) (i : I) :
    ∀ j, readPeg (beltEdge s i j) = some (i,j) :=
  belt_slots _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Frontier

end Xinghan.Plane
