import FifteenTwigGraph

/-!
从任一条边开始延长无弦路径，只需不可再延长，不用求最长路径。
-/
namespace Xinghan.Marked.Twig

variable {S : Type} {g : S → S → Bool} {x y z p q : S} {t v s r : List S}

inductive Path (g : S → S → Bool) : List S → Prop where
  | one (a) : Path g [a]
  | next {a b u} (old : Path g (b::u)) (fresh : a ∉ b::u)
      (edge : g a b) (miss : near g a u = []) : Path g (a::b::u)

theorem Path.tree (h : Path g t) : Sapling g t := by
  induction h with
  | one a => exact .root a
  | next _ f e m ih => exact .add ih f (by rw [near_pos e,m]; rfl)

theorem Path.trim (h : Path g (t++r)) (m : t ≠ []) : Path g t := by
  induction t with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil => exact .one _
    | cons b u =>
      rw [List.cons_append,List.cons_append] at h
      cases h with
      | next k f e d =>
        apply Path.next (ih k (by simp)) _ e
        · apply near_nil.mpr
          exact fun i j => (near_nil.mp d) i (List.mem_append_left _ j)
        intro j
        apply f
        exact List.mem_append_left _ j

theorem prefix_pair (j : y ∈ t) (k : z ∈ t) (u : y ≠ z) :
    ∃ l r, t = l++r ∧ ((y ∈ l ∧ z ∉ l) ∨ (z ∈ l ∧ y ∉ l)) := by
  induction t with
  | nil => contradiction
  | cons a t ih =>
    by_cases p : y = a
    · exact ⟨[a],t,rfl,.inl ⟨by simp [p],by simp [← p,Ne.symm u]⟩⟩
    by_cases q : z = a
    · exact ⟨[a],t,rfl,.inr ⟨by simp [q],by simp [← q,u]⟩⟩
    obtain ⟨l,r,w,two⟩ := ih ((List.mem_cons.mp j).resolve_left p)
      ((List.mem_cons.mp k).resolve_left q)
    refine ⟨a::l,r,by rw [w]; rfl,?_⟩
    simpa only [List.mem_cons,p,q,false_or] using two

def Block (g : S → S → Bool) (s : List S) (x : S) (t : List S) :=
  ∀ a ∈ s, a ∉ x::t → g x a → near g a t ≠ []

theorem path_stop (h : Simple g) (sub : x::p::r ⊆ s) (w : Path g (x::p::r))
    (k : Nat) (size : s.length ≤ (x::p::r).length + k) :
    ∃ a b l, a::b::l ⊆ s ∧ Path g (a::b::l) ∧ Block g s a (b::l) := by
  induction k generalizing x p r with
  | zero =>
    refine ⟨x,p,r,sub,w,?_⟩
    intro i j f
    have d := (List.nodup_cons.mpr ⟨f,w.tree.fresh⟩).length_le_of_subset
      (List.cons_subset.mpr ⟨j,sub⟩ : i::x::p::r ⊆ s)
    simp only [List.length_cons] at d size
    omega
  | succ k ih =>
    by_cases last : Block g s x (p::r)
    · exact ⟨x,p,r,sub,w,last⟩
    apply Classical.byContradiction
    intro no
    apply last
    intro i j f a e
    apply no
    exact ih (List.cons_subset.mpr ⟨j,sub⟩) (.next w f (h.rev a) e)
      (by simp only [List.length_cons] at size ⊢; omega)

theorem cubic_path (h : Simple g) (u : s ≠ []) (cu : Cubic g s) :
    ∃ a b l, a::b::l ⊆ s ∧ Path g (a::b::l) ∧ Block g s a (b::l) := by
  obtain ⟨b,j⟩ := List.exists_mem_of_ne_nil _ u
  have e := cu _ j
  cases r : near g b s with
  | nil => rw [r] at e; contradiction
  | cons a l =>
    have t : a ∈ near g b s := r ▸ List.mem_cons_self
    obtain ⟨i,v⟩ := near_mem.mp t
    have f : a ∉ [b] := by simpa using h.diff (h.rev v)
    exact path_stop h (List.cons_subset.mpr ⟨i,(by simp [j] : [b] ⊆ s)⟩)
      (.next (.one b) f (h.rev v) rfl) s.length (by omega)

theorem path_out [DecidableEq S] (h : Simple g) (n : s.Nodup) (cu : Cubic g s)
    (sub : x::p::r ⊆ s) (w : Path g (x::p::r)) :
    ∃ y z, y ∈ s ∧ z ∈ s ∧ g x y ∧ g x z ∧
      y ∉ x::p::r ∧ z ∉ x::p::r ∧ y ≠ z := by
  obtain ⟨l,k⟩ := ordered_rest n w.tree.fresh sub
  have ni := k.symm.nodup n
  obtain ⟨_,nl,d⟩ := List.pairwise_append.mp ni
  have count := cu.perm k x (by simp)
  cases w with
  | next _ _ e miss =>
    rw [near_app,near_here h,near_pos e,miss] at count
    have b : (near g x l).length = 2 := by simp at count; omega
    have nl' : (near g x l).Nodup := nl.sublist List.filter_sublist
    match v : near g x l with
    | [y,z] =>
      obtain ⟨j,j'⟩ := near_mem.mp (show y ∈ near g x l by rw [v]; simp)
      obtain ⟨u,u'⟩ := near_mem.mp (show z ∈ near g x l by rw [v]; simp)
      rw [v] at nl'
      have bys : l ⊆ s := fun _ m => k.subset (List.mem_append_right _ m)
      exact ⟨y,z,bys j,bys u,j',u',fun m => d y m y j rfl,
        fun m => d z m z u rfl,by simpa using nl'⟩
    | [] | [_] | _::_::_::_ => rw [v] at b; simp at b

end Xinghan.Marked.Twig
