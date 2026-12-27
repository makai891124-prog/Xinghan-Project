import ThirteenInsertSplit

/-! 若旧图上已可积分，只有新弦可能不一致，两张新表同时检出它。 -/

namespace Xinghan.Joint.Insert

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse Xinghan.Joint.Excursion
open Xinghan.Joint.FillRim (triangular)
variable {K M R : V → Prop} {m n : V}

open Xinghan.Joint.Meetings
open Xinghan.Joint.Crossing (skew)
open Xinghan.Flux (Integrates)
variable {rows : List (List (Edge V))}
open Xinghan.Joint.Cover
open Xinghan.Joint.FillRim (addEdge add_support)
variable {fs ts us : List (functional V)} {f g q : functional V} {I J : fieldOf V} {o : V}

theorem new_ok (p : skew W) {ψ : V → Int}
    (q : ∀ i j, G.edge i j → W i j = ψ j - ψ i) (e : W x y = ψ y - ψ x) :
    Integrates (addEdge G x y).edge W := by
  refine ⟨ψ,?_⟩
  intro i j h
  rcases h with h|⟨d,a|a,b|b⟩
  · exact q _ _ h
  · exact (d (a.trans b.symm)).elim
  · exact a.symm ▸ b.symm ▸ e
  · subst i j
    rw [p y x,e]
    omega
  exact (d (a.trans b.symm)).elim

theorem marked_new (k : Travel G.edge x y A) (l : Travel G.edge y x B) (p : skew W)
    (h : Integrates G.edge W) (bad : ¬Integrates (addEdge G x y).edge W) :
    signal (total ((y,x)::A) W) = 1 ∧ signal (total ((x,y)::B) W) = 1 := by
  obtain ⟨ψ,e⟩ := h
  have ne : W x y ≠ ψ y - ψ x := fun w => bad (new_ok p e w)
  have a : total A W = ψ y - ψ x := k.telescopes e
  have b : total B W = ψ x - ψ y := l.telescopes e
  rw [total_cons,total_cons,a,b,p y x]
  unfold signal
  exact ⟨ite_eq_right (by omega),ite_eq_right (by omega)⟩

theorem signal_sum (a b : Int) : signal (a+b) ≤ signal a + signal b := by
  unfold signal
  split <;> split <;> split <;> omega

end Xinghan.Joint.Insert
