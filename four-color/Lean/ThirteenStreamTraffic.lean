import ThirteenStreamAlone

/-! 只记录净次数。两份邻边表合在一起守恒，单列只能在共同邻点产生流入流出。 -/

namespace Xinghan.Joint.Stream

open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

def localEdges (G : Graph V) (L : Bool → V → Prop) (E : List (V × V)) :=
  ∀ a b, flow E a b ≠ 0 → G.edge a b ∧ ∃ i, L i a ∧ L (!i) b

def anchorsOnly (L R : Bool → V → Prop) (E : List (V × V)) :=
  ∀ K : V → Prop, (∀ i a, L i a → R i a → ¬K a) → out E K = 0

structure Traffic (G : Graph V) (x y : V) (F L R : Bool → V → Prop)
    (E D : List (V × V)) : Prop where
  bands : Bands G x y F L R
  left : localEdges G L E
  right : localEdges G R D
  sum : ∀ K, out E K + out D K = 0
  single : anchorsOnly L R E
  other : anchorsOnly R L D

theorem Traffic.swap (t : Traffic G x y F L R E D) : Traffic G y x F R L D E where
  bands := t.bands.swap
  left := t.right
  right := t.left
  sum K := by rw [Int.add_comm]; exact t.sum K
  single := t.other
  other := t.single

theorem tag_eq {k : Bool} (m : Bands G x y F L R) (h : L i a) (g : F k a) : k = i := by
  apply Classical.byContradiction
  intro n
  rw [Bool.eq_not_of_ne n] at g
  exact m.split _ _ (m.inside h) g

theorem Traffic.step (t : Traffic G x y F L R E D) (h : L i a)
    (ab : flow E a b ≠ 0) : G.edge a b ∧ L (!i) b := by
  obtain ⟨e,k,g,u⟩ := t.left a b ab
  rw [tag_eq t.bands h (t.bands.inside g)] at u
  exact ⟨e,u⟩

theorem leave (m : Bands G x y F L R) (h : L i a) {k : Bool} (t : L k b) (n : b ≠ a) :
    beyond G (F i) x y a b := by
  obtain ⟨nx,ny⟩ := m.away _ _ (m.inside t)
  refine ⟨nx,ny,?_⟩
  intro w
  have eq := tag_eq m t w.ends
  subst k
  exact n (m.unique h t w).symm

theorem reverse_flow (k : flow E a b ≠ 0) : flow E b a ≠ 0 := by
  rw [flow_skew E]
  omega

end Xinghan.Joint.Stream
