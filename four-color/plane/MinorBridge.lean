import ThreeEach
import Return

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {A B : Reduction.Graph V}

def asGraph (h : Neighbours R) : Reduction.Graph V :=
  ⟨R,fun {_ _} e => h.back _ _ e,fun i e => h.diff i i e rfl⟩

lemma undirected_graph (A : Reduction.Graph V) : Neighbours A.edge :=
  ⟨fun _ _ h => A.symm h,fun _ _ e => by rintro rfl;exact A.irr _ e⟩

lemma drawing_minor (h : Drawn A.edge) (m : Reduction.Minor A B) : Drawn B.edge := by
  induction m with
  | sub sub => exact fewer_edges h sub
  | @contract A i j e =>
    have r : Reduction.rename i j = fuse i j := by
      funext k
      by_cases d : k = i
      · subst k
        rw [Reduction.rename_at,fuse_here]
      · rw [Reduction.rename_off d]
        exact (ite_eq_right d).symm
    rw [r]
    exact collapse_edge h e ((undirected_graph A).diff _ _ e)
  | trans _ _ ih1 ih2 => exact ih2 (ih1 h)

lemma clique_list (hr : Neighbours R) (l : List V) (h : l.Pairwise R) :
    l.Nodup ∧ CompleteWithin R l.toFinset := by
  induction l with
  | nil =>
    exact ⟨List.nodup_nil,fun _ t => False.elim (by simp at t)⟩
  | cons a l ih =>
    obtain ⟨x,y⟩ := List.pairwise_cons.mp h
    obtain ⟨nd,cl⟩ := ih y
    refine ⟨List.nodup_cons.mpr ⟨fun t => hr.diff a a (x _ t) rfl,nd⟩,?_⟩
    rw [List.toFinset_cons]
    exact full_add hr cl (fun _ e => x _ (List.mem_toFinset.mp e))

lemma drawing_excludes (h : Drawn A.edge) : ¬Reduction.K5 A ∧ ¬Reduction.K33 A := by
  have hr := undirected_graph A
  constructor
  · rintro ⟨l,s,p⟩
    obtain ⟨nd,cl⟩ := clique_list hr l p
    obtain ⟨a,ha,b,hb,n,t⟩ := nonadjacent_five hr h ((List.toFinset_card_of_nodup nd).trans s)
    exact t (cl a ha b hb n)
  · rintro ⟨l,r,a,b,c,d,e⟩
    exact exclude_bipartite hr h ((List.toFinset_card_of_nodup c).trans a)
      ((List.toFinset_card_of_nodup d).trans b)
      (fun i hi j hj => e i j (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj))

/-- The precise direction of planarity transfer needed by the older
    fixed-graph return arguments. No characterization theorem is imported. -/
theorem drawing_planar (h : Drawn A.edge) : Reduction.Planar A :=
  fun _ m => drawing_excludes (drawing_minor h m)

end Xinghan.Plane
