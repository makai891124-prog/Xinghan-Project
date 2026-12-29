import FifteenTwigPath

/-!
路径端点外的两个邻居各自接到旧路径。若接点不同，截到较早相遇的一点。
-/
namespace Xinghan.Marked.Twig

variable {S : Type} {g : S → S → Bool} {x y z p q : S} {t v s r : List S}

theorem fits_three (cu : Cubic g s) (a : x ∈ s) (b : t ⊆ s)
    (tr : Sapling g t) (out : x ∉ t) (one : g x p) (two : g x y) (three : g x z)
    (m : p ∈ t) (j : y ∈ t) (k : z ∈ t) (d : [p,y,z].Nodup) : Catch g s := by
  have sub : [p,y,z] ⊆ near g x t :=
    List.cons_subset.mpr ⟨near_mem.mpr ⟨m,one⟩,List.cons_subset.mpr
      ⟨near_mem.mpr ⟨j,two⟩,List.cons_subset.mpr ⟨near_mem.mpr ⟨k,three⟩,
        List.nil_subset _⟩⟩⟩
  exact ⟨x,a,t,b,tr,out,triple cu a b tr.fresh (d.length_le_of_subset sub)⟩

theorem one_contact (h : Simple g) (cu : Cubic g s) (no : ¬Catch g s)
    (b : x::t ⊆ s) (w : Sapling g (x::t)) (i : y ∈ s)
    (f : y ∉ x::t) (e : g x y) (l : near g y t ≠ []) :
    ∃ a, near g y t = [a] := by
  cases k : near g y t with
  | nil => contradiction
  | cons a r =>
    cases r with
    | nil => exact ⟨a,rfl⟩
    | cons d r =>
      apply False.elim
      apply no
      refine ⟨y,i,x::t,b,w,f,triple cu i b w.fresh ?_⟩
      rw [near_pos (h.rev e),k]
      simp

theorem keep_one (n : t.Nodup) (l : near g x s = [p]) (b : t ⊆ s) (k : p ∈ t) :
    (near g x t).length = 1 := by
  have m : p ∈ near g x s := by simp [l]
  have u := near_mem.mpr ⟨k,(near_mem.mp m).2⟩
  have a := near_mono g x n b
  rw [l,List.length_cons,List.length_nil] at a
  exact Nat.le_antisymm a (List.length_pos_of_mem u)

theorem keep_none (l : near g x s = [p]) (b : t ⊆ s) (k : p ∉ t) :
    near g x t = [] := by
  apply near_nil.mpr
  intro a i j
  have m : a ∈ near g x s := near_mem.mpr ⟨b i,j⟩
  rw [l,List.mem_singleton] at m
  exact k (m ▸ i)

theorem take_two (cu : Cubic g s) (sub : p::r ⊆ s)
    (w : Sapling g (p::r)) (i : x ∈ s) (j : y ∈ s) (k : z ∈ s)
    (one : g x p) (two : g x y) (three : g x z)
    (fx : x ∉ p::r) (fy : y ∉ x::p::r) (fz : z ∉ x::p::r) (d : y ≠ z)
    (a : (near g y (p::r)).length = 1) (b : (near g z (y::p::r)).length = 1) :
    Catch g s := by
  simp only [List.mem_cons,not_or] at fx fy fz
  have w' : Sapling g (z::y::p::r) :=
    .add (.add w (by simp [fy]) a) (by simp [fz,Ne.symm d]) b
  have t := List.cons_subset.mpr ⟨k,List.cons_subset.mpr ⟨j,sub⟩⟩
  exact fits_three cu i t w' (by simp [fx,Ne.symm fy.1,Ne.symm fz.1])
    one two three (by simp) (by simp) (by simp)
    (by simp [d,Ne.symm fy.2.1,Ne.symm fz.2.1])

theorem first_touch (h : Simple g) (cu : Cubic g s) (sub : x::p::r ⊆ s)
    (w : Path g (x::p::r)) (j : y ∈ s) (k : z ∈ s) (two : g x y) (three : g x z)
    (fy : y ∉ x::p::r) (fz : z ∉ x::p::r) (d : y ≠ z) (ed : g y z)
    {a b : S} (l : near g y (p::r) = [a]) (n : near g z (p::r) = [b])
    {u v : List S} (e : p::r = u++v) (m : a ∈ u) (o : b ∉ u) : Catch g s := by
  cases w with
  | next path fx one miss =>
    cases u with
    | nil => contradiction
    | cons c t =>
      rw [List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      have b' : p::t ⊆ p::(t++v) := fun _ g' => List.mem_append_left _ g'
      have b'' : x::p::t ⊆ x::p::(t++v) := fun _ g' => List.mem_append_left _ g'
      have tr := (Path.trim (t := p::t) (r := v) path (by simp)).tree
      have no := keep_none n b' o
      refine take_two cu (fun _ g' => sub (List.mem_cons_of_mem _ (b' g'))) tr
        (sub List.mem_cons_self) j k one two three (fun m => fx (b' m))
        (fun m => fy (b'' m)) (fun m => fz (b'' m)) d (keep_one tr.fresh l b' m) ?_
      rw [near_pos (h.rev ed),no]
      rfl


theorem shared_touch (h : Simple g) (cu : Cubic g s) (clear : Clear g s)
    (sub : x::p::r ⊆ s) (w : Path g (x::p::r)) (j : y ∈ s) (k : z ∈ s)
    (two : g x y) (three : g x z) (ed : g y z)
    (l : near g y (p::r) = [q]) (n : near g z (p::r) = [q]) : Catch g s := by
  obtain ⟨m,e⟩ := near_mem.mp (show q ∈ near g y (p::r) by simp [l])
  have u := (near_mem.mp (show q ∈ near g z (p::r) by simp [n])).2
  have i := sub List.mem_cons_self
  have v := sub (List.mem_cons_of_mem _ m)
  cases w with
  | next path fx one miss =>
    rcases List.mem_cons.mp m with rfl|mq
    · exact False.elim (clear x i q v y j z k one two three (h.rev e) (h.rev u) ed)
    have zero := near_nil.mp miss q mq
    have f : x ≠ q := fun a => fx (List.mem_cons_of_mem _ (a ▸ mq))
    have tr : Sapling g [x,z,q] := by
      have a : Sapling g [z,q] :=
        .add (.root q) (by simp [h.diff u]) (by rw [near_pos u]; rfl)
      exact .add a (by simp [h.diff three,f]) (by rw [near_pos three,near_neg zero]; rfl)
    have b : [x,z,q] ⊆ s := by simp [i,k,v]
    exact fits_three cu j b tr (by simp [h.diff (h.rev two),h.diff ed,h.diff e])
      (h.rev two) ed e (by simp) (by simp) (by simp) tr.fresh

theorem tree_exists [DecidableEq S] (h : Simple g) (n : s.Nodup) (u : s ≠ [])
    (cu : Cubic g s) (clear : Clear g s) : Catch g s := by
  obtain ⟨x,p,r,sub,w,last⟩ := cubic_path h u cu
  obtain ⟨y,z,j,k,two,three,fy,fz,d⟩ := path_out h n cu sub w
  apply Classical.byContradiction
  intro no
  obtain ⟨a,l⟩ := one_contact h cu no sub w.tree j fy two (last y j fy two)
  obtain ⟨b,o⟩ := one_contact h cu no sub w.tree k fz three (last z k fz three)
  apply no
  by_cases edge : g y z
  · by_cases eq : a = b
    · subst b
      exact shared_touch h cu clear sub w j k two three edge l o
    have ma := (near_mem.mp (show a ∈ near g y (p::r) by simp [l])).1
    have mb := (near_mem.mp (show b ∈ near g z (p::r) by simp [o])).1
    obtain ⟨l',r',f,jj⟩ := prefix_pair ma mb eq
    rcases jj with q|q
    · exact first_touch h cu sub w j k two three fy fz d edge l o f q.1 q.2
    · exact first_touch h cu sub w k j three two fz fy (Ne.symm d) (h.rev edge) o l f q.1 q.2
  cases w with
  | next path fx one miss =>
    refine take_two cu (List.cons_subset.mp sub).2 path.tree (sub List.mem_cons_self) j k
      one two three fx fy fz d (by simp [l]) ?_
    rw [near_neg (fun e => edge (h.rev e)),o]
    rfl

end Xinghan.Marked.Twig
