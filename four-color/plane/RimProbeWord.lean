import MixRaise

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


abbrev Ink := Fin 4

def links (a : Ink) : List Ink → Ink → Prop
  | [], z => a ≠ z
  | b :: r, z => a ≠ b ∧ links b r z

def proper : List Ink → Prop
  | [] => False
  | a :: r => links a r a

def turn : List Ink → List Ink
  | [] => []
  | a :: r => r ++ [a]

variable {a b c d : Ink} {t u : List Ink}

lemma links_last (a b c : Ink) (t : List Ink) :
    links a (t ++ [b]) c ↔ links a t b ∧ b ≠ c := by
  induction t generalizing a with
  | nil => simp [links]
  | cons x r ih => simp [links,ih,and_assoc]

lemma proper_turn (t : List Ink) : proper (turn t) ↔ proper t := by
  rcases t with _|⟨a,_|⟨b,r⟩⟩
  · rfl
  · rfl
  simp [turn,proper,links_last,links,and_comm]

lemma turn_size (t : List Ink) : (turn t).length = t.length := by
  cases t <;> simp [turn]

lemma turn_set (t : List Ink) : (turn t).toFinset = t.toFinset := by
  ext x
  cases t <;> simp [turn]

lemma two_items (e : proper t) : ∃ a b r, t = a :: b :: r := by
  rcases t with _|⟨a,_|⟨b,r⟩⟩
  · exact e.elim
  · simp [proper,links] at e
  exact ⟨a,b,r,rfl⟩

lemma spread (e : proper t) : 2 ≤ t.length := by
  obtain ⟨a,b,r,rfl⟩ := two_items e
  simp

end Frontier

end Xinghan.Plane
