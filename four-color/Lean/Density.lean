import Bridge

/-!
# 沿公共邻点少的边收缩，直接估计边数

两端点之间的一条边消失，每个共同邻点让两条旧边合为一条。
若能在每个非空子式中找到至多两个公共邻点的边，一步最多少三条边。
这里的非空是指有边。整个计数在无重复的顶点支撑表上进行。
-/

namespace Xinghan.Reduction

open Xinghan.Euler (degreeSum neighbors)

variable {V : Type} {G H : Graph V} {x y z : V} {s t : List V}

/-- 向邻点的候选表中增加一个名字。 -/
theorem degree_cons (E : V → V → Prop) (x y : V) (s : List V) :
    (neighbors E (x :: s) y).length =
      (neighbors E s y).length + (by classical exact if E y x then 1 else 0 : Nat) := by
  classical
  by_cases e : E y x <;> simp [neighbors, e]

theorem degree_shift (G : Graph V) (s : List V) (x : V) (r : List V) :
    (r.map (fun z => (neighbors G.edge (x :: s) z).length)).sum =
    (r.map (fun z => (neighbors G.edge s z).length)).sum + (neighbors G.edge r x).length := by
  induction r with
  | nil => simp [neighbors]
  | cons z r ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih,
      degree_cons, degree_cons]
    by_cases h : G.edge x z
    · rw [ite_eq_left h, ite_eq_left (G.symm h)]
      omega
    · have h' : ¬ G.edge z x := fun e => h (G.symm e)
      rw [ite_eq_right h, ite_eq_right h']
      omega

/-- 每条与新顶点相接的边对总度数贡献二，两个方向各一次。 -/
theorem degreeSum_cons (G : Graph V) (x : V) (s : List V) :
    degreeSum G.edge (x :: s) =
      degreeSum G.edge s + 2 * (neighbors G.edge s x).length := by
  unfold degreeSum
  rw [List.map_cons, List.sum_cons, degree_shift, degree_cons, ite_eq_right (G.irr x)]
  omega

theorem degreeSum_perm (G : Graph V) (h : s.Perm t) :
    degreeSum G.edge s = degreeSum G.edge t := by
  classical
  unfold degreeSum
  have eq : (fun x => (neighbors G.edge s x).length) =
            (fun x => (neighbors G.edge t x).length) := by
    funext x
    exact (h.filter (fun z => decide (G.edge x z))).length_eq
  rw [eq]
  exact (h.map _).sum_nat

theorem degreeSum_congr
    (same : ∀ x y, x ∈ s → y ∈ s → (G.edge x y ↔ H.edge x y)) :
    degreeSum G.edge s = degreeSum H.edge s := by
  classical
  unfold degreeSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  apply congrArg List.length
  unfold neighbors
  apply List.filter_congr
  intro w hw
  simp [same u w hu hw]

theorem degreeSum_zero (G : Graph V) (empty : ¬ ∃ x y, G.edge x y) (s : List V) :
    degreeSum G.edge s = 0 := by
  induction s with
  | nil => rfl
  | cons x r ih =>
    have no : neighbors G.edge r x = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro u hu
      exact empty ⟨x,u,(Euler.mem_neighbors.mp hu).2⟩
    rw [degreeSum_cons, ih, no]
    rfl

theorem degreeSum_three (G : Graph V) (len : s.length = 3) :
    ∃ m : Nat, degreeSum G.edge s = 2*m ∧ m ≤ 3 := by
  match s with
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
  | [x,y,z] =>
    rw [degreeSum_cons, degreeSum_cons, degreeSum_cons]
    have h := Euler.neighbors_length (E := G.edge) (s := [y,z]) x
    have k := Euler.neighbors_length (E := G.edge) (s := [z]) y
    have t : degreeSum G.edge [] = 0 := rfl
    have u : (neighbors G.edge [] z).length = 0 := rfl
    simp only [List.length_cons, List.length_nil] at h k
    exact ⟨(neighbors G.edge [y,z] x).length + (neighbors G.edge [z] y).length,
      by omega, by omega⟩

/-- 缩边后的普通端点只有自己一个原像。 -/
theorem rename_only {u w : V} (h : w ≠ y) (eq : rename x y u = w) : u = w := by
  by_cases p : u = x
  · rw [p,rename_at] at eq
    exact False.elim (h eq.symm)
  · exact (rename_off p).symm.trans eq

theorem contracted_outside {u w : V} (ux : u ≠ x) (uy : u ≠ y)
    (wx : w ≠ x) (wy : w ≠ y) :
    (image G (rename x y)).edge u w ↔ G.edge u w := by
  constructor
  · rintro ⟨_,a,b,e,ea,eb⟩
    rw [← rename_only uy ea, ← rename_only wy eb]
    exact e
  · intro e
    exact ⟨fun h => G.irr _ (h ▸ e),u,w,e,rename_off ux,rename_off wx⟩

/-- 新端点的邻集是原先两个邻集在剩余顶点中的并集。 -/
theorem contracted_at (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) :
    (image G (rename x y)).edge y z ↔ G.edge x z ∨ G.edge y z := by
  constructor
  · rintro ⟨_,a,b,e,ea,eb⟩
    rw [← rename_only zy eb]
    by_cases eq : a = x
    · exact .inl (eq ▸ e)
    · exact .inr (((rename_off eq).symm.trans ea) ▸ e)
  · rintro (e|e)
    · exact ⟨zy.symm, x, z, e, rename_at _ _, rename_off zx⟩
    · exact ⟨zy.symm, y, z, e, rename_off xy.symm, rename_off zx⟩

theorem contracted_support [DecidableEq V] (hs : Supports G s)
    (e : G.edge x y) :
    Supports (image G (rename x y)) (s.erase x) := by
  have xy : x ≠ y := by
    rintro rfl
    exact G.irr x e
  have keep : ∀ u, u ∈ s → rename x y u ∈ s.erase x := by
    intro u hu
    by_cases eq : u = x
    · rw [eq, rename_at]
      exact (List.mem_erase_of_ne xy.symm).mpr (hs.2 _ _ e).2
    · rw [rename_off eq]
      exact (List.mem_erase_of_ne eq).mpr hu
  refine ⟨hs.1.erase _,?_⟩
  rintro _ _ ⟨_,u,w,a,rfl,rfl⟩
  exact ⟨keep _ (hs.2 _ _ a).1, keep _ (hs.2 _ _ a).2⟩

noncomputable def overlap (G : Graph V) (x y : V) (s : List V) : List V :=
  neighbors (fun u z => G.edge u z ∧ G.edge y z) s x

theorem overlap_bound (nd : s.Nodup) (all : ∀ z, z ∈ t ↔ G.edge x z ∧ G.edge y z) :
    (overlap G x y s).length ≤ t.length := by
  have unique : (overlap G x y s).Nodup := Euler.neighbors_nodup nd x
  exact unique.length_le_of_subset
    (fun z hz => (all z).mpr (Euler.mem_neighbors.mp hz).2)

/-- 邻集的容斥计数。 -/
theorem count_union
    (hu : ∀ z ∈ s, H.edge y z ↔ G.edge x z ∨ G.edge y z) :
    (neighbors G.edge s x).length + (neighbors G.edge s y).length =
    (neighbors H.edge s y).length + (overlap G x y s).length := by
  unfold overlap
  induction s with
  | nil => rfl
  | cons z r ih =>
    have eq := hu z List.mem_cons_self
    have tail := ih (fun w hw => hu w (List.mem_cons_of_mem _ hw))
    rw [degree_cons, degree_cons, degree_cons, degree_cons]
    by_cases a : G.edge x z <;> by_cases b : G.edge y z <;>
      simp [eq,a,b] <;> omega

/-- 精确损失是缩去的那一条边和每个公共邻点各一条。 -/
theorem contraction_count [DecidableEq V] (hs : Supports G s) (e : G.edge x y) :
    degreeSum G.edge s =
      degreeSum (image G (rename x y)).edge (s.erase x) +
        2 * (1 + (overlap G x y ((s.erase x).erase y)).length) := by
  have xy : x ≠ y := by
    rintro rfl
    exact G.irr x e
  let r := (s.erase x).erase y
  let K := image G (rename x y)
  have hy : y ∈ s.erase x := (List.mem_erase_of_ne xy.symm).mpr (hs.2 _ _ e).2
  have perm : (s.erase x).Perm (y :: r) := List.perm_cons_erase hy
  have perm' : s.Perm (x :: y :: r) :=
    (List.perm_cons_erase (hs.2 _ _ e).1).trans (perm.cons x)
  have awayX : ∀ z ∈ r, z ≠ x := by
    intro z hz eq
    subst z
    exact hs.1.not_mem_erase (List.mem_of_mem_erase hz)
  have awayY : ∀ z ∈ r, z ≠ y := by
    intro z hz eq
    subst z
    exact (hs.1.erase x).not_mem_erase hz
  have common : degreeSum K.edge r = degreeSum G.edge r :=
    degreeSum_congr (fun u w hu hw =>
      contracted_outside (awayX u hu) (awayY u hu) (awayX w hw) (awayY w hw))
  have inc : (neighbors G.edge r x).length + (neighbors G.edge r y).length =
      (neighbors K.edge r y).length + (overlap G x y r).length :=
    count_union (fun z hz => contracted_at xy (awayX z hz) (awayY z hz))
  change degreeSum G.edge s = degreeSum K.edge (s.erase x) +
    2 * (1 + (overlap G x y r).length)
  rw [degreeSum_perm G perm', degreeSum_perm K perm,
    degreeSum_cons G x, degreeSum_cons G y, degreeSum_cons K y,
    degree_cons G.edge y x, ite_eq_left e, common]
  omega

/-- 只使用轻边的存在性，不计算面数，也不枚举平面嵌入。 -/
theorem density_of_light
    (light : ∀ (G : Graph V) (s : List V), Planar G → Supports G s →
      (∃ x y, G.edge x y) → ∃ x y, G.edge x y ∧ ∃ t : List V,
      t.Nodup ∧ (∀ z, z ∈ t ↔ G.edge x z ∧ G.edge y z) ∧ t.length ≤ 2) :
    Density V := by
  classical
  suffices step : ∀ n, ∀ (G : Graph V) (s : List V), n = s.length →
      Planar G → Supports G s → Euler.Counts G.edge s from
    fun G s p h => step s.length G s rfl p h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G s len p hs
    apply Euler.counts_iff_edges.mpr
    intro ge
    by_cases small : s.length = 3
    · obtain ⟨m,hm,le⟩ := degreeSum_three G small
      exact ⟨m,hm,by omega⟩
    by_cases some : ∃ x y, G.edge x y
    · obtain ⟨x,y,e,t,_,all,le⟩ := light G s p hs some
      have sub := contracted_support hs e
      have planar := planarMinor p (Minor.contract e)
      have shrink := List.length_erase_of_mem (hs.2 _ _ e).1
      have smaller : (s.erase x).length < n := by omega
      have counts := ih _ smaller _ _ rfl planar sub
      obtain ⟨m,hm,mb⟩ := Euler.counts_iff_edges.mp counts (by omega)
      have bound := overlap_bound ((hs.1.erase x).erase y) all
      refine ⟨m + (1 + (overlap G x y ((s.erase x).erase y)).length), ?_, ?_⟩
      · rw [contraction_count hs e, hm, Nat.mul_add 2 m]
      · omega
    · exact ⟨0, degreeSum_zero G some s, by omega⟩

end Xinghan.Reduction
