import ThirteenStreamCarry

/-! 从一条净量非零的邻边向任一侧继续走，必达共同邻点。 -/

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

def active (E : List (V × V)) (a b : V) : Prop := flow E a b ≠ 0

theorem active_edge (e : Adj (active E) a b) : active E a b := e.elim id reverse_flow

def wing (E : List (V × V)) (a b : V) := Walk (active E) (fun i => i ≠ a) b

theorem Traffic.into_channel (t : Traffic G x y F L R E D) (h : L i a)
    (e : active E a b) (p : wing E a b u) :
    channel G (F i) x y a b u := by
  unfold wing at p
  induction p with
  | start n => exact .start (leave t.bands h (t.step h e).2 n)
  | @step v w _ q n ih =>
    obtain ⟨vw,_,_,w₀⟩ := t.left v w (active_edge q)
    exact ih.step (.inl vw) (leave t.bands h w₀ n)

theorem Traffic.no_return (t : Traffic G x y F L R E D) (e : active E a b)
    (p : wing E a b c) (q : active E a c) : b = c := by
  obtain ⟨ab,i,h,k⟩ := t.left _ _ e
  obtain ⟨ac,l⟩ := t.step h q
  exact alone t.bands h k l ab ac (t.into_channel h e p)

theorem Traffic.anchor (t : Traffic G x y F L R E D) (e : active E a b) :
    ∃ z i, L i z ∧ R i z ∧ wing E a b z := by
  have n : ¬wing E a b a := fun h => h.ends rfl
  have y : b ≠ a := by rintro rfl; exact G.irr _ (t.left _ _ e).1
  have r : wing E a b b := .start y
  have w : out E (wing E a b) = flow E b a := by
    apply out_single r n
    intro i j q k u
    have m : j = a := Classical.byContradiction fun no => k (q.step (.inl u) no)
    subst j
    exact ⟨(t.no_return e q (reverse_flow u)).symm,rfl⟩
  apply Classical.byContradiction
  intro no
  exact reverse_flow e (w.symm.trans (t.single _ fun i z l r p => no ⟨z,i,l,r,p⟩))

end Xinghan.Joint.Stream
