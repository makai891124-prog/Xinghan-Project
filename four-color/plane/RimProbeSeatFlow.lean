import RimProbeSeatLift

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

structure RimMarks (M : V → Fin 5 → Prop) (R : V → V → Prop) (x : V)
    (p : Fin 5 → V) : Prop where
  space : ∀ a, a ≠ x → spacedMarks M a
  faces : ∀ a b c, omitAt R x a b → omitAt R x b c → omitAt R x c a → faceMarks M a b c
  rim : ∀ i, solo M (p i) (2-i)
  present : ∀ i, p i ≠ x

def starGap (M : V → Fin 5 → Prop) (R : V → V → Prop) (x a : V) (k : Fin 5) :=
  ∀ b, (omitAt R x a b ∨ omitAt R x b a) → ¬forkAt M b k

structure Pivots (M : V → Fin 5 → Prop) (R : V → V → Prop) (x : V)
    (g d : V → Fin 5) : Prop where
  centre : ∀ a, a ≠ x → lit M a → markedAt M a (g a)
  gap : ∀ a, a ≠ x → ¬lit M a → starGap M R x a (d a)

theorem RimMarks.pivots (u : RimMarks M R x p)
    (w : ∀ a, a ≠ x → ¬lit M a → ∃ k, starGap M R x a k) :
    ∃ g d, Pivots M R x g d := by
  have f (a) : ∃ i, a ≠ x → lit M a → markedAt M a i := by
    by_cases e : a ≠ x ∧ lit M a
    · obtain ⟨i,r⟩ := (u.space a e.1).centre e.2
      exact ⟨i,fun _ _ => r⟩
    exact ⟨0,fun r t => (e ⟨r,t⟩).elim⟩
  have m (a) : ∃ i, a ≠ x → ¬lit M a → starGap M R x a i := by
    by_cases e : a ≠ x ∧ ¬lit M a
    · obtain ⟨i,r⟩ := w a e.1 e.2
      exact ⟨i,fun _ _ => r⟩
    exact ⟨0,fun r t => (e ⟨r,t⟩).elim⟩
  choose g l using f
  choose d t using m
  exact ⟨g,d,l,t⟩

def seatFlow (M : V → Fin 5 → Prop) (g d : V → Fin 5) (a b : V) : ℤ :=
  if lit M a then
    if lit M b then seatTurn (g a) (g b) else -rootVal M g (d b) a
  else if lit M b then rootVal M g (d a) b else 0

lemma seatFlow.skew (M : V → Fin 5 → Prop) (g d : V → Fin 5) (a b : V) :
    seatFlow M g d a b = -seatFlow M g d b a := by
  unfold seatFlow
  split_ifs <;> first | exact seatTurn.skew _ _ | omega

lemma RimMarks.rim_flow (h : RimMarks M R x p) (w : Pivots M R x g d) (i : Fin 5) :
    seatFlow M g d (p i) (p (i+1)) = -2 := by
  have l (i) : lit M (p i) := ⟨_,(h.rim i).here⟩
  have f (i) := (h.rim i).where_marked (w.centre _ (h.present i) (l i))
  simp only [seatFlow,ite_eq_left (l _),f]
  exact (by decide : ∀ i : Fin 5, seatTurn (2-i) (2-(i+1)) = -2) i
end Frontier

end Xinghan.Plane
