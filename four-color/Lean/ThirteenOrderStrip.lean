import ThirteenOrderBands

/-! 两列外邻点。各列不自交，不要求列与列之间除了端点不再相遇。 -/

namespace Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {F L R : Bool → V → Prop} {i : Bool}

inductive Strip (G : Graph V) (L : Bool → V → Prop) :
    Bool → V → List V → V → Prop where
  | stop {i : Bool} {a : V} : L i a → Strip G L i a [] a
  | step {i : Bool} {a b z : V} {l : List V} : L i a → G.edge a b → a ∉ b :: l →
      Strip G L (!i) b l z → Strip G L i a (b :: l) z

theorem Strip.first (p : Strip G L i a l z) : L i a := by
  cases p with
  | stop h | step h => exact h

theorem Strip.last_mem (p : Strip G L i a l z) : z ∈ a :: l := by
  induction p with
  | stop => simp
  | step _ _ _ _ h => exact List.mem_cons_of_mem _ h

theorem Strip.along (p : Strip G L i a l z)
    (ok : ∀ b ∈ a :: l, ∀ k, L k b → K b) : Walk G.edge K a z := by
  induction p with
  | stop h => exact .start (ok _ (by simp) _ h)
  | step h e _ t ih =>
    have path := ih (fun b m => ok b (List.mem_cons_of_mem _ m))
    exact reverse_walk ((reverse_walk path).step (.inr e) (ok _ (by simp) _ h))

theorem Bands.skip (m : Bands G x y F L R) (h : L i a)
    (p : Strip G L (!i) b l z) (no : a ∉ b :: l) :
    Walk G.edge (fun j => j ≠ x ∧ j ≠ y ∧ ¬reach G (F i) a j) b z := by
  apply p.along
  intro c mem k t
  have inc := m.inside t
  obtain ⟨hx,hy⟩ := m.away _ _ inc
  refine ⟨hx,hy,?_⟩
  intro r
  by_cases same : k = i
  · subst k
    exact no ((m.unique h t r).symm ▸ mem)
  rw [Bool.eq_not_of_ne same] at inc
  exact m.split _ _ r.ends inc

theorem Bands.meet (m : Bands G x y F L R) (h : L i a) (k : R i b)
    (p : Walk G.edge (F i) a b) (f : Strip G L (!i) c l z)
    (g : Strip G R (!i) d s z) (ac : G.edge a c) (bd : G.edge b d)
    (left : a ∉ c :: l) (right : b ∉ d :: s) :
    Walk G.edge (F (!i)) c d := by
  apply m.next h k p f.first g.first ac bd
  apply (m.skip h f left).append
  apply Fixed.stay_inside (reverse_walk (m.swap.skip k g right))
  intro j t
  obtain ⟨ny,nx,no⟩ := t.ends
  exact ⟨nx,ny,fun w => no ((reverse_walk p).append w)⟩

end Xinghan.Joint.Ordered
