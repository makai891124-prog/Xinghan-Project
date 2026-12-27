import ThirteenStreamLine

/-! 将整条有向路径逐位传到另一列，另一列也无重复。 -/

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

theorem opposite_mem {T : V → V → Prop} (r : Parallel T l s) (m : b ∈ s) :
    ∃ a ∈ l, T a b := by
  induction r with
  | nil => cases m
  | cons t _ ih =>
    rcases List.mem_cons.mp m with rfl|h
    · exact ⟨_,by simp,t⟩
    obtain ⟨d,q,e⟩ := ih h
    exact ⟨d,List.mem_cons_of_mem _ q,e⟩

theorem same_left (m : Bands G x y F L R)
    (h : Together G F L R a b) (q : Together G F L R c b) : c = a := by
  obtain ⟨i,x,y,p⟩ := h
  obtain ⟨j,k,l,r⟩ := q
  have e := tag_eq m.swap y r.ends
  subst j
  exact m.unique k x (r.append (reverse_walk p))

theorem Traffic.lift (t : Traffic G x y F L R E D) (q : Strand E a l z)
    (m : L i a) (k : R i b) (p : Walk G.edge (F i) a b) (h : ∃ j, R j z) :
    ∃ s, Strand D b s z ∧ Parallel (Together G F L R) (a :: l) (b :: s) := by
  induction q generalizing i b with
  | stop =>
    have eq := (t.bands.row _).fixed m (t.bands.same m h) k p
    subst b
    exact ⟨_,.stop,.cons ⟨_,m,k,p⟩ .nil⟩
  | @step a c z l e n _ ih =>
    obtain ⟨d,y,r,eq⟩ := t.carry m k p e
    have f : active D b d := by rw [active,eq]; exact Int.neg_ne_zero.mpr e
    obtain ⟨s,r',ps⟩ := ih (t.step m e).2 y r h
    have w : Together G F L R a b := ⟨_,m,k,p⟩
    have nb : b ∉ d :: s := by
      intro u
      obtain ⟨j,v,t'⟩ := opposite_mem ps u
      exact n (same_left t.bands w t' ▸ v)
    exact ⟨_,.step f nb r',.cons w ps⟩

theorem Traffic.both_lines (t : Traffic G x y F L R E D) (e : active E a b) :
    ∃ u v i l s, L i u ∧ R i u ∧ Strand E u l v ∧ Strand D u s v ∧
      a ∈ u :: l ∧ b ∈ u :: l ∧ Parallel (Together G F L R) (u :: l) (u :: s) := by
  obtain ⟨u,v,i,j,l,lu,ru,_,rv,r,ma,mb⟩ := t.line e
  obtain ⟨s,h,p⟩ := t.lift r lu ru (.start (t.bands.inside lu)) ⟨j,rv⟩
  exact ⟨_,_,_,_,_,lu,ru,r,h,ma,mb,p⟩

end Xinghan.Joint.Stream
