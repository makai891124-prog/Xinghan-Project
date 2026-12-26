import Density

/-!
# 五轮在禁子式定义下确实平面

证明一个稍强的命题。图的支撑至多有六个点，指定一个中心以后，
其余每个点至多有两个非中心邻点。第一次缩边后至多剩五个点，
除原中心和合并点以外，各点的度仍不超过三。再缩一条边至多剩四个点。
-/

namespace Xinghan.WheelPlanar

open Xinghan.Reduction

variable {α : Type} {G H : Graph α} {s t : List α} {v x y : α}

theorem outside (nd : s.Nodup) (lt : t.length < s.length) :
    ∃ u ∈ s, u ∉ t := by
  apply Classical.byContradiction
  intro h
  have sub : s ⊆ t := fun {u} hu =>
    Classical.byContradiction (fun no => h ⟨u,hu,no⟩)
  exact Nat.not_le_of_lt lt (nd.length_le_of_subset sub)

theorem clique_distinct (h : s.Pairwise G.edge) : s.Nodup :=
  List.Pairwise.imp (R := G.edge) (S := fun i j => i ≠ j) (fun {i j} e (eq : i = j) => G.irr j (eq ▸ e)) h

theorem clique_edge (h : s.Pairwise G.edge) (hx : x ∈ s) (hy : y ∈ s)
    (ne : x ≠ y) : G.edge x y := by
  induction s with
  | nil => simp at hx
  | cons a l ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact first y ((List.mem_cons.mp hy).resolve_left ne.symm)
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact G.symm (first x hx')
    · exact ih rest hx' hy'

/-- 一个五点团里每个点都必须有四个不同的邻点。 -/
theorem exclude_k5 (except : List α) (len : except.length < 5)
    (bound : ∀ u, u ∉ except → ∃ a b d, ∀ w, G.edge u w → w = a ∨ w = b ∨ w = d) :
    ¬ K5 G := by
  rintro ⟨l,size,connected⟩
  have nd := clique_distinct connected
  obtain ⟨u,hu,free⟩ := outside nd (size.symm ▸ len)
  obtain ⟨a,b,d,neighbors⟩ := bound u free
  have sub : l ⊆ [u,a,b,d] := by
    intro w hw
    by_cases same : w = u
    · simp [same]
    have inList := neighbors w (clique_edge connected hu hw (Ne.symm same))
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact .inr inList
  have le := nd.length_le_of_subset sub
  rw [size] at le
  exact Nat.not_succ_le_self 4 le

theorem small_no_k5 (hs : Supports G s) (lt : s.length < 5) : ¬ K5 G := by
  apply exclude_k5 s lt
  intro u free
  exact ⟨u,u,u,fun w e => (free (hs.2 u w e).1).elim⟩

theorem small_no_k33 (hs : Supports G s) (small : s.length ≤ 5) : ¬ K33 G := by
  rintro ⟨l,r,nl,nr,dl,dr,edges⟩
  have all : (l ++ r).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨dl,dr,?_⟩
    intro i hi j hj eq
    subst j
    exact G.irr i (edges i i hi hj)
  obtain ⟨u,hu,_⟩ := outside (t := []) dl (by rw [nl]; simp)
  obtain ⟨w,hw,_⟩ := outside (t := []) dr (by rw [nr]; simp)
  have sub : l ++ r ⊆ s := by
    intro i hi
    rcases List.mem_append.mp hi with a | a
    · exact (hs.2 i w (edges i w a hw)).1
    · exact (hs.2 u i (edges u i hu a)).2
  have bound := all.length_le_of_subset sub
  rw [List.length_append,nl,nr] at bound
  omega

/-- 不要求中心与每一点相邻，也不要求外围完整成环。 -/
def TwoOthers (G : Graph α) (v : α) : Prop :=
  ∀ i, i ≠ v → ∃ a b, ∀ j, G.edge i j → j = v ∨ j = a ∨ j = b

theorem TwoOthers.no_k5 (h : TwoOthers G v) : ¬ K5 G := by
  apply exclude_k5 [v] (by simp)
  intro u out
  obtain ⟨a,b,k⟩ := h u (by simpa using out)
  exact ⟨v,a,b,k⟩

/-- 在二分图中，若另一侧没有中心，这一侧的非中心点不够三条边。 -/
theorem TwoOthers.force_center (h : TwoOthers G v)
    (ns : s.length = 3) (nt : t.length = 3) (ds : s.Nodup) (dt : t.Nodup)
    (all : ∀ i j, i ∈ s → j ∈ t → G.edge i j) : v ∈ t := by
  obtain ⟨i,hi,away⟩ := outside (t := [v]) ds (by simp [ns])
  obtain ⟨a,b,lim⟩ := h i (by simpa using away)
  apply Classical.byContradiction
  intro no
  have sub : t ⊆ [a,b] := by
    intro j hj
    rcases lim j (all i j hi hj) with eq | eq
    · exact (no (eq ▸ hj)).elim
    · simpa using eq
  have le := dt.length_le_of_subset sub
  rw [nt] at le
  exact Nat.not_succ_le_self 2 le

theorem TwoOthers.no_k33 (h : TwoOthers G v) : ¬ K33 G := by
  rintro ⟨l,r,nl,nr,dl,dr,all⟩
  have right := h.force_center nl nr dl dr all
  have left := h.force_center nr nl dr dl (fun i j a b => G.symm (all j i b a))
  exact G.irr v (all v v left right)

/-- 缩边后，除 v 和 y 之外的点，它的邻点都来自原邻点的像。 -/
theorem TwoOthers.after_contract (h : TwoOthers G v) (x y : α) :
    ¬ K5 (image G (rename x y)) := by
  apply exclude_k5 [v,y] (by simp)
  intro i free
  have iv : i ≠ v := fun eq => free (by simp [eq])
  have iy : i ≠ y := fun eq => free (by simp [eq])
  obtain ⟨a,b,lim⟩ := h i iv
  refine ⟨rename x y v,rename x y a,rename x y b,?_⟩
  rintro j ⟨_,u,w,e,fu,fw⟩
  have ident := rename_only iy fu
  subst u
  rcases lim w e with eq|eq|eq
  · exact .inl (fw.symm.trans (congrArg _ eq))
  · exact .inr (.inl (fw.symm.trans (congrArg _ eq)))
  · exact .inr (.inr (fw.symm.trans (congrArg _ eq)))

/-- 两个阶段。缩边前保留外围度数约束，缩边后用支撑与团界。 -/
def Safe (G : Graph α) (v : α) : Prop :=
  ∃ s, Supports G s ∧
    ((s.length ≤ 6 ∧ TwoOthers G v) ∨ (s.length ≤ 5 ∧ ¬ K5 G))

theorem Safe.sub (safe : Safe G v) (incl : ∀ i j, H.edge i j → G.edge i j) :
    Safe H v := by
  obtain ⟨s,hs,h⟩ := safe
  refine ⟨s,⟨hs.1,fun i j e => hs.2 i j (incl i j e)⟩,?_⟩
  rcases h with ⟨size,low⟩ | ⟨size,forbid⟩
  · refine .inl ⟨size,?_⟩
    intro i iv
    obtain ⟨a,b,lim⟩ := low i iv
    exact ⟨a,b,fun j e => lim j (incl i j e)⟩
  · right
    refine ⟨size,?_⟩
    rintro ⟨l,n,all⟩
    exact forbid ⟨l,n,all.imp (fun {i j} e => incl i j e)⟩

theorem Safe.contract (safe : Safe G v) (edge : G.edge x y) :
    Safe (image G (rename x y)) v := by
  classical
  obtain ⟨s,hs,h⟩ := safe
  have len := List.length_erase_of_mem (hs.2 x y edge).1
  have support := contracted_support hs edge
  refine ⟨s.erase x,support,.inr ?_⟩
  rcases h with ⟨size,low⟩ | ⟨size,_⟩
  · exact ⟨by omega,low.after_contract x y⟩
  · exact ⟨by omega,small_no_k5 support (by omega)⟩

theorem Safe.minor (safe : Safe G v) (m : Minor G H) : Safe H v := by
  induction m with
  | sub h => exact safe.sub h
  | contract e => exact safe.contract e
  | trans _ _ a b => exact b (a safe)

theorem Safe.planar (safe : Safe G v) : Planar G := by
  intro H m
  obtain ⟨s,hs,h⟩ := safe.minor m
  rcases h with ⟨_,low⟩ | ⟨size,no⟩
  · exact ⟨low.no_k5,low.no_k33⟩
  · exact ⟨no,small_no_k33 hs size⟩

theorem two_others_planar (hs : Supports G s) (size : s.length ≤ 6)
    (h : TwoOthers G v) : Planar G :=
  Safe.planar (v := v) ⟨s,hs,.inl ⟨size,h⟩⟩

end Xinghan.WheelPlanar
