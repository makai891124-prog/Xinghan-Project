import ThirteenCrossHub

/-! 从任意可重复的路中取出只在端点接触指定点集的一段。保留两端共同可达性。 -/

namespace Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

def room (G : Graph V) (K : V → Prop) (a b z : V) :=
  z = a ∨ z = b ∨ K z ∧ arm G K a z ∧ arm G K b z

theorem room_path (au : G.edge a u) (bv : G.edge b v) (p : Walk G.edge K u v) :
    Walk G.edge (room G K a b) a b := by
  have extend {w : V} (q : Walk G.edge K u w) :
      Walk G.edge K w v → Walk G.edge (room G K a b) a w := by
    induction q with
    | start start =>
      intro r
      exact (Walk.start (E := G.edge) (ok := room G K a b) (x := a) (.inl rfl)).step (.inl au)
        (.inr (.inr ⟨start,⟨u,au,.start start⟩,⟨v,bv,r⟩⟩))
    | @step i j s t hj ih =>
      intro tail
      have rest : Walk G.edge K i v :=
        ((Walk.start s.ends).step t hj).append tail
      exact (ih rest).step t (.inr (.inr ⟨hj,⟨u,au,reverse_walk (s.step t hj)⟩,⟨v,bv,tail⟩⟩))
  exact (extend p (.start p.ends)).step (.inr bv) (.inr (.inl rfl))

theorem room_prefix (p : Walk G.edge A a z) (only : ∀ i, A i → i = a ∨ i = b ∨ K i) :
    Walk G.edge (room G K a b) a b ∨ z = a ∨ arm G K a z := by
  induction p with
  | start => exact .inr (.inl rfl)
  | @step i j _ e allow ih =>
    have ij := undirect e
    rcases ih with done | rfl | ⟨u,au,t⟩
    · exact .inl done
    · rcases only j allow with rfl|rfl|m
      · exact .inr (.inl rfl)
      · exact .inl ((Walk.start (E := G.edge) (ok := room G K i j) (x := i) (.inl rfl)).step e (.inr (.inl rfl)))
      exact .inr (.inr ⟨j,ij,.start m⟩)
    rcases only j allow with h|rfl|m
    · exact .inr (.inl h)
    · exact .inl (room_path au (G.symm ij) (reverse_walk t))
    exact .inr (.inr ⟨u,au,((Walk.start m).step (.inr ij) (reverse_walk t).ends).append t⟩)

theorem narrow (p : Walk G.edge A a b) (only : ∀ i, A i → i = a ∨ i = b ∨ K i)
    (no : ¬K b) : Walk G.edge (room G K a b) a b := by
  rcases room_prefix p only with h|rfl|⟨u,_,t⟩
  · exact h
  · exact .start (.inl rfl)
  exact (no (reverse_walk t).ends).elim

def carry (A B : V → Prop) (a b x : V) :=
  ∀ i, B i → ¬ A i ∨ i = a ∨ i = b ∨ i = x

theorem room_lift (p : Walk G.edge B c d) (keep : carry A B a b x)
    (next : ∀ i j, (¬ A i ∨ i = a ∨ i = b ∨ i = x) →
      (¬ A j ∨ j = a ∨ j = b ∨ j = x) → G.edge i j → H.edge i j) :
    Walk H.edge B c d := by
  induction p with
  | start h => exact .start h
  | step w e g ih => exact ih.step (.inl (next _ _ (keep _ w.ends) (keep _ g) (undirect e))) g

end Xinghan.Joint.Crossing
