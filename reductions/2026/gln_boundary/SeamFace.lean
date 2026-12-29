import SeamCollapse

noncomputable section
open scoped BigOperators
namespace Xinghan.Boundary

namespace Palette

variable {n : ℕ} {K : Type} [Field K] (p : Palette K)

/-!
Low-degree blindness first forces invariance under adjacent transpositions.
Rotating the starting point gives all adjacent positions. Except for a
constant word, an orbit then contains some a,b,a with a ≠ b, forbidden
by the existence of a starting colour avoiding zero.
-/

lemma any_swap (ih : p.TestsFace (n+1)) {f : Table K (n+2)}
    (hf : p.OnFace f) (h : p.shallow f) (a b : D) (l r : List D) :
    readList f (l ++ a :: b :: r) = readList f (l ++ b :: a :: r) := by
  induction l generalizing f r with
  | nil =>
    by_cases hr : r.length = n
    · obtain ⟨x,rfl⟩ := list_as_word hr
      simp only [List.nil_append,← list_push, read_ofFn]
      exact p.head_swap ih hf h a b x
    · simp [readList, hr]
  | cons t l hl =>
    rw [List.cons_append,List.cons_append,read_move,read_move]
    simp only [List.append_assoc, List.cons_append]
    exact hl (p.rotate_face hf) (p.shallow_rot h) _

lemma reorder (ih : p.TestsFace (n+1)) {f : Table K (n+2)}
    (hf : p.OnFace f) (h : p.shallow f) {l r : List D} (hp : l.Perm r) :
    ∀ pre : List D, readList f (pre ++ l) = readList f (pre ++ r) := by
  induction hp with
  | nil => exact fun _ => rfl
  | cons x hq hh =>
    intro pre
    simpa using hh (pre ++ [x])
  | swap x y l => exact fun pre => p.any_swap ih hf h _ _ pre l
  | trans _ _ h1 h2 => exact fun pre => (h1 pre).trans (h2 pre)

lemma split_repeat (l : List D) (hl : 4 ≤ l.length) :
    (∃ a, ∀ b ∈ l, b = a) ∨ ∃ a b r, a ≠ b ∧ l.Perm (a::b::a::r) := by
  by_cases h : ∃ a, ∀ b ∈ l, b = a
  · exact .inl h
  push Not at h
  have hn : ¬l.Nodup := fun hz => by
    have ht := hz.length_le_card
    simp only [D,Fintype.card_fin] at ht
    omega
  obtain ⟨a,ha⟩ := List.exists_duplicate_iff_not_nodup.mpr hn
  have hc := List.duplicate_iff_two_le_count.mp ha
  have hm : a ∈ l := List.count_pos_iff.mp (by omega)
  have hh : a ∈ l.erase a := List.count_pos_iff.mp (by rw [List.count_erase_self]; omega)
  obtain ⟨b,hb,hne⟩ := h a
  have hb' : b ∈ (l.erase a).erase a := by
    rwa [List.mem_erase_of_ne hne,List.mem_erase_of_ne hne]
  refine Or.inr ⟨a,b,((l.erase a).erase a).erase b,Ne.symm hne,?_⟩
  refine (List.perm_cons_erase hm).trans (List.Perm.cons _ ?_)
  refine (List.perm_cons_erase hh).trans ?_
  exact (List.Perm.cons _ (List.perm_cons_erase hb')).trans (List.Perm.swap b a _)

lemma constant_only (ih : p.TestsFace (n+1)) (hn : 4 ≤ n+2)
    {f : Table K (n+2)} (hf : p.OnFace f) (h : p.shallow f)
    (x : Word (n+2)) (hx : f x ≠ 0) : ∀ i, x i = x 0 := by
  rcases split_repeat (List.ofFn x) (by simpa using hn) with ⟨a,ha⟩|⟨a,b,r,hab,hp⟩
  · intro i
    exact (ha _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).trans (ha _ (List.mem_ofFn.mpr ⟨0,rfl⟩)).symm
  · have hh := p.reorder ih hf h hp []
    simp only [List.nil_append, read_ofFn] at hh
    obtain ⟨y,hy⟩ := list_as_word ((hp.length_eq.symm).trans List.length_ofFn)
    rw [← hy,read_ofFn] at hh
    obtain ⟨s,hs⟩ := hf y (hh ▸ hx)
    rw [hy] at hs
    exact (p.avoid_aba hab r s s hs).elim

lemma constant_probe {f : Table K (n+1)} (h : p.shallow f)
    (hc : ∀ x, f x ≠ 0 → ∀ i, x i = x 0) (hn : 2 ≤ n+1) :
    ∀ x, f x = 0 := by
  let g : Table K 1 := fun t => ∑ y : Word n, f (push (t 0) y)
  have he : ∀ t : Word 1, p.moment g t = 0 := by
    intro t
    let z : Word n := fun _ => 0
    have hd : cost (push (t 0) z) ≤ n+1 := by
      rw [cost_push,show cost z = 0 by simp [cost,z]]
      have := (t 0).isLt
      omega
    have hm := h _ hd
    rw [moment,sum_push] at hm
    rw [moment,sum_push]
    simpa [g,mark_push,Finset.sum_mul,z,mark,Fin.prod_univ_succ] using hm
  have hg := p.all_zero g he
  apply word_cases
  intro a x
  by_contra hx
  have hs := hg (fun _ => a)
  change (∑ y : Word n, f (push a y)) = 0 at hs
  rw [Fintype.sum_eq_single x] at hs
  · exact hx hs
  intro y hy
  by_contra hne
  apply hy
  funext j
  have h1 := hc (push a y) hne j.succ
  have h2 := hc (push a x) hx j.succ
  simpa only [push_zero,push_succ] using h1.trans h2.symm

theorem polygon (n : ℕ) : p.TestsFace (n+3) := by
  induction n with
  | zero =>
    intro f hf h
    apply p.complete (p.exact_face hf)
    intro d hk
    exact h d (keep_cost (by decide : 3 ≤ 3) d hk)
  | succ n ih =>
    intro f hf h
    exact p.constant_probe h (p.constant_only ih (by omega) hf h) (by omega)

theorem face_bound (hn : 3 ≤ n) (f : Table K n) (hf : p.OnFace f) :
    (∃ x, f x ≠ 0) ↔ ∃ d, keep d ∧ cost d ≤ n ∧ p.moment f d ≠ 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  constructor
  · rintro ⟨x,hx⟩
    by_contra! h
    apply hx
    apply p.polygon k f hf _ x
    intro d hd
    by_contra hne
    obtain ⟨u,hu,hc,_,hz⟩ := p.prune (p.exact_face hf) d hne
    exact hz (h u hu (hc.trans hd))
  · rintro ⟨d,_,_,hd⟩
    by_contra! h
    exact hd (by simp [moment,h])

end Palette
end Xinghan.Boundary
