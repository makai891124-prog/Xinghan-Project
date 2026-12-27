import ThirteenStreamChannel

/-! 一侧有净次数的每条邻边，另一侧必有对应实边，次数逐边反号。 -/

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

theorem Traffic.carry (t : Traffic G x y F L R E D) (h : L i a) (k : R i b)
    (m : Walk G.edge (F i) a b) (e : flow E a c ≠ 0) :
    ∃ d, R (!i) d ∧ Walk G.edge (F (!i)) c d ∧ flow D b d = -flow E a c := by
  have o := t.bands
  obtain ⟨ac,l⟩ := t.step h e
  let K := channel G (F i) x y a c
  have n : c ≠ a := by rintro rfl; exact G.irr _ ac
  have u : K c := .start (leave o h l n)
  have z := t.exact_entry h u (reverse_flow e)
  have total := t.sum K
  change out E K = flow E c a at z
  have w : out D K ≠ 0 := by have r := flow_skew E c a; omega
  obtain ⟨d,j,f,g,r⟩ := out_nonzero w
  have f' := f
  unfold K at f' g
  rw [same_channel m c] at f' g
  obtain ⟨rfl,bd,r₁⟩ := t.swap.entry k f' g r
  have z' := t.swap.exact_entry k f' r
  rw [←same_channel m c] at z'
  exact ⟨d,r₁,o.next h k m l r₁ ac bd f,by
    rw [flow_skew D]
    have q := flow_skew E c a
    unfold K at z total
    omega⟩

theorem Traffic.correspond (t : Traffic G x y F L R E D) (h : L i a) (k : R i b)
    (m : Walk G.edge (F i) a b) (e : flow E a c ≠ 0) (n : R (!i) d)
    (p : Walk G.edge (F (!i)) c d) : flow D b d = -flow E a c := by
  obtain ⟨y',g,q,x⟩ := t.carry h k m e
  rw [t.bands.swap.unique n g ((reverse_walk p).append q)]
  exact x

end Xinghan.Joint.Stream
