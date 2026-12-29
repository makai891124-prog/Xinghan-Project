import FifteenTwigFork
import FifteenTwigTree

/-!
简单辅助图、最大度至多三、不含四团。允许不连通。构造不以着色为参数。
-/
namespace Xinghan.Marked.Twig

open Q

variable {S : Type} {g : S → S → Bool} {x y z p q : S} {t v s r : List S}
variable [DecidableEq S]

def Built (g : S → S → Bool) (s : List S) :=
  ∃ t, t.Perm s ∧ ∃ d, LiveFilm t (edges g t) d ∧ ∀ i ∈ t, d i ≤ 2

theorem leaf_move (h : Simple g) (n : s.Nodup) (thin : Thin g s) (clear : Clear g s)
    (recurOn : ∀ v : List S, v.length < s.length → v.Nodup → Thin g v → Clear g v → Built g v)
    (i : x ∈ s) (low : (near g x s).length ≤ 2) : Built g s := by
  have k : (x::s.erase x).Perm s :=
    List.cons_perm_iff_perm_erase.mpr ⟨i,List.Perm.refl _⟩
  have b := (List.cons_subset.mp k.subset).2
  have l := k.length_eq
  rw [List.length_cons] at l
  obtain ⟨v,p,d,live,bound⟩ := recurOn (s.erase x) (by omega) (n.erase _)
    (thin.sub (n.erase _) b) (clear.sub b)
  have q := (p.cons x).trans k
  have fresh := (List.nodup_cons.mp (q.symm.nodup n)).1
  rw [← near_perm g x q,near_here h] at low
  have small : (tips (near g x v)).length ≤ 2 := by simpa [tips] using low
  refine ⟨x::v,q,_,grow_live live fresh (tips_used g x v) small,?_⟩
  intro a m
  unfold newDots
  split
  · omega
  next z => exact bound _ ((List.mem_cons.mp m).resolve_left z)

theorem cubic_move (h : Simple g) (n : s.Nodup) (cu : Cubic g s) (clear : Clear g s)
    (recurOn : ∀ v : List S, v.length < s.length → v.Nodup → Thin g v → Clear g v → Built g v)
    (u : s ≠ []) : Built g s := by
  obtain ⟨a,i,l,b,w,f,m⟩ := tree_exists h n u cu clear
  have j : (a::l).Nodup := List.nodup_cons.mpr ⟨f,w.fresh⟩
  have r : (l.reverse++[a]).Perm (a::l) := by
    simpa using ((List.reverse_perm l).append_right [a]).trans List.perm_append_comm
  obtain ⟨t,k⟩ := ordered_rest n (r.symm.nodup j) (r.subset.trans (List.cons_subset.mpr ⟨i,b⟩))
  rw [List.append_assoc,List.singleton_append] at k
  have nt := (List.nodup_cons.mp (List.pairwise_append.mp (k.symm.nodup n)).2.1).2
  have sub : t ⊆ s := fun _ it => k.subset (List.mem_append_right _ (List.mem_cons_of_mem _ it))
  have len := k.length_eq
  rw [List.length_append,List.length_cons] at len
  obtain ⟨v,p,d,live,bound⟩ := recurOn t (by omega) nt (cu.thin.sub nt sub) (clear.sub sub)
  have q := ((p.cons a).append_left l.reverse).trans k
  refine ⟨_,q,_,place_live h w (q.symm.nodup n) (cu.perm q) m live,?_⟩
  intro y e
  unfold place
  split
  · decide
  next f =>
    split
    · decide
    next g' =>
      exact bound _ ((List.mem_cons.mp ((List.mem_append.mp e).resolve_left
        (fun k => f (List.mem_reverse.mp k)))).resolve_left g')

theorem build_bounded (h : Simple g) (k : Nat) (e : s.length ≤ k)
    (n : s.Nodup) (thin : Thin g s) (clear : Clear g s) : Built g s := by
  by_cases z : s = []
  · subst s
    exact ⟨[],List.Perm.refl _,_,petal_live .empty,by simp⟩
  induction k generalizing s with
  | zero =>
    have f : s.length = 0 := by omega
    exact False.elim (z (List.length_eq_zero_iff.mp f))
  | succ k ih =>
    have go (v : List S) (l : v.length < s.length) (a : v.Nodup)
        (b : Thin g v) (c : Clear g v) : Built g v := by
      by_cases t : v = []
      · subst v
        exact ⟨[],List.Perm.refl _,_,petal_live .empty,by simp⟩
      exact ih (by omega) a b c t
    by_cases small : ∃ a ∈ s, (near g a s).length ≤ 2
    · obtain ⟨a,i,f⟩ := small
      exact leaf_move h n thin clear go i f
    have cu : Cubic g s := by
      intro a i
      have hi := thin a i
      have lo : ¬ (near g a s).length ≤ 2 := fun p => small ⟨a,i,p⟩
      omega
    exact cubic_move h n cu clear go z

theorem build (h : Simple g) (n : s.Nodup) (thin : Thin g s) (clear : Clear g s) :
    Built g s := build_bounded h s.length (Nat.le_refl _) n thin clear

end Xinghan.Marked.Twig
