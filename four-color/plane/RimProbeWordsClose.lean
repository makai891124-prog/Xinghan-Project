import RimProbeWordsTests

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {n : ℕ} {a b c : Hue} {u : List Hue} {P S : List Hue → Prop}

lemma wideWord.all (h : wideWord n u) (e : 5 ≤ n) : fourWords u := by
  have q : u.toFinset = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by rw [show (Finset.univ : Finset Hue).card = 4 by decide];exact h.2.2.2.2 e)
  exact ⟨h.2.1,fun d => List.mem_toFinset.mp (q.symm ▸ Finset.mem_univ d)⟩

theorem four_pass (h : 5 ≤ n) : earPass n fourWords := by
  intro P t
  obtain ⟨l,w,v⟩ := t.wide
  exact ⟨l,w.all h,v⟩

def fanClose : ℕ → List Hue → Prop
  | 0 => finalThree
  | n+1 => oneEar (fanClose n)

lemma fanClose.legal (n : ℕ) : EarTest (n+3) (fanClose n) := by
  induction n with
  | zero => exact .three
  | succ n ih => exact .one (by omega) ih

lemma fanClose.avoid (e : fanClose n (a::u)) : a ∉ u := by
  induction n generalizing u with
  | zero =>
    obtain ⟨j,p⟩ := (show finalThree (a::u) from e)
    obtain ⟨b,c,rfl⟩ := List.length_eq_two.mp (by simpa using j : u.length = 2)
    simp [cleanLoop,List.isChain_cons_cons] at p
    exact fun d => (List.mem_cons.mp d).elim p.1 (fun h => p.2.2 (List.mem_singleton.mp h).symm)
  | succ n ih =>
    obtain ⟨a',b,c,l,y,t,_,w⟩ := e
    obtain ⟨rfl,rfl⟩ := List.cons.inj y
    exact fun d => (List.mem_cons.mp d).elim t (ih w)

def newInterval (S : List Hue → Prop) (l : List Hue) :=
  ∃ a c u, l = c::u ∧ S (a::u) ∧ a ≠ c ∧ cleanLoop l

def missingInk (S : List Hue → Prop) :=
  ∃ l, S l ∧ ∃ c, c ∉ l

theorem newInterval.forces (h : earPass (n+3) (newInterval S)) : missingInk S := by
  obtain ⟨l,⟨a,c,u,rfl,s,t,_⟩,f⟩ := h _ (fanClose.legal n)
  exact ⟨_,s,c,fun d => (List.mem_cons.mp d).elim (Ne.symm t) (fanClose.avoid f)⟩

theorem four_fails_expansion (n : ℕ) : ¬earPass (n+3) (newInterval fourWords) := by
  intro h
  obtain ⟨l,t,c,w⟩ := newInterval.forces h
  exact w (t.2 c)

lemma fanClose.of_avoid (k : u.length = n+2)
    (p : cleanLoop (a::u)) (h : a ∉ u) : fanClose n (a::u) := by
  induction n generalizing u with
  | zero => exact (show finalThree (a::u) from ⟨by simp [k],p⟩)
  | succ n ih =>
    match u with
    | [] => simp at k
    | [_] => simp at k
    | b::c::l =>
      obtain ⟨r,t⟩ := List.isChain_cons_cons.mp p
      obtain ⟨s,v⟩ := List.isChain_cons_cons.mp t
      have w := (not_or.mp (mt List.mem_cons.mpr h)).2
      exact (show oneEar (fanClose n) (a::b::c::l) from
        ⟨a,c,b,l,rfl,r,s,ih (by simp only [List.length_cons] at k ⊢;omega)
          (List.isChain_cons_cons.mpr ⟨(not_or.mp (mt List.mem_cons.mpr w)).1,v⟩) w⟩)

lemma cleanLoop.replace (p : cleanLoop (a::u)) (h : c ∉ u) : cleanLoop (c::u) := by
  match u with
  | [] => simp [cleanLoop,List.isChain_cons_cons] at p
  | b::l =>
    have v : List.IsChain (· ≠ ·) ((b::l) ++ [a]) := (List.isChain_cons_cons.mp p).2
    apply List.isChain_cons_cons.mpr
    refine ⟨(not_or.mp (mt List.mem_cons.mpr h)).1,?_⟩
    apply (List.isChain_append (l₁:=b::l) (l₂:=[c])).mpr
    refine ⟨(List.isChain_append.mp v).1,by simp,?_⟩
    intro i d j t
    have e : c = j := by simpa using t
    subst j
    exact fun y => h (y ▸ List.mem_of_mem_getLast? d)
end Frontier

end Xinghan.Plane
