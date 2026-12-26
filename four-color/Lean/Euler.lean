import Std

/-!
# 由欧拉计数提取一个度至多五的顶点

本文件只处理计数。由图嵌入推出顶点、边、面关系是独立的几何步骤。
-/

namespace Xinghan.Euler

variable {V : Type} {E : V → V → Prop} {s : List V}

noncomputable def neighbors (E : V → V → Prop) (s : List V) (v : V) : List V := by
  classical
  exact s.filter (fun x => decide (E v x))

theorem mem_neighbors {x v : V} :
    x ∈ neighbors E s v ↔ x ∈ s ∧ E v x := by
  classical
  simp [neighbors]

theorem neighbors_nodup (hn : s.Nodup) (v : V) : (neighbors E s v).Nodup := by
  classical
  exact hn.filter _

theorem neighbors_length (v : V) : (neighbors E s v).length ≤ s.length := by
  classical
  exact List.length_filter_le _ _

noncomputable def degreeSum (E : V → V → Prop) (s : List V) : Nat :=
  (s.map (fun v => (neighbors E s v).length)).sum

/--
有至少三个顶点时，假定握手计数、欧拉关系的下界和面边总数下界。
连通情形可取等式 n + f = m + 2。多分量时只需 n + f ≥ m + 2。
这里没有假设每一个面都是三角形。
-/
def Counts (E : V → V → Prop) (s : List V) : Prop :=
  3 ≤ s.length → ∃ m f : Nat,
    degreeSum E s = 2*m ∧ m + 2 ≤ s.length + f ∧ 3*f ≤ 2*m

/-- 消去面数见证。只有孤立点或极少边时也可直接使用全图边数界。 -/
theorem counts_iff_edges :
    Counts E s ↔ (3 ≤ s.length →
      ∃ m : Nat, degreeSum E s = 2*m ∧ m + 6 ≤ 3*s.length) := by
  constructor
  · intro hc h
    obtain ⟨m, f, hm, he, hf⟩ := hc h
    exact ⟨m, hm, by omega⟩
  · intro he h
    obtain ⟨m, hm, hb⟩ := he h
    exact ⟨m, m + 2 - s.length, hm, by omega, by omega⟩

theorem degreeSum_bound (hc : Counts E s) (h : 3 ≤ s.length) :
    degreeSum E s + 12 ≤ 6 * s.length := by
  obtain ⟨m, f, hm, he, hf⟩ := hc h
  omega

theorem sum_lower (d : V → Nat) (k : Nat) (xs : List V) (h : ∀ x ∈ xs, k ≤ d x) :
    k * xs.length ≤ (xs.map d).sum := by
  induction xs with
  | nil => simp
  | cons v vs ih =>
    have hv := h v List.mem_cons_self
    have hvs := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons]
    omega

theorem degreeSum_lt (hne : s ≠ []) (hc : Counts E s) :
    degreeSum E s < 6 * s.length := by
  by_cases h : 3 ≤ s.length
  · have := degreeSum_bound hc h
    omega
  · have small : ∀ xs : List V,
        (xs.map (fun v => (neighbors E s v).length)).sum ≤ 2 * xs.length := by
      intro xs
      induction xs with
      | nil => simp
      | cons v vs ih =>
        have hv := neighbors_length (E := E) (s := s) v
        rw [List.length_cons, List.map_cons, List.sum_cons]
        omega
    have hpos := List.length_pos_iff.mpr hne
    unfold degreeSum
    have := small s
    omega

theorem low_of_sum (hn : s.Nodup) (hs : ∀ x y, E x y → x ∈ s ∧ y ∈ s)
    (hlt : degreeSum E s < 6 * s.length) :
    ∃ v, v ∈ s ∧ ∃ ns : List V,
      ns.Nodup ∧ (∀ x, x ∈ ns ↔ E v x) ∧ ns.length ≤ 5 := by
  apply Classical.byContradiction
  intro none
  have hlarge : ∀ v ∈ s, 6 ≤ (neighbors E s v).length := by
    intro v hv
    have hmem : ∀ x, x ∈ neighbors E s v ↔ E v x :=
      fun x => mem_neighbors.trans ⟨And.right, fun h => ⟨(hs v x h).2, h⟩⟩
    have hnle : ¬ (neighbors E s v).length ≤ 5 :=
      fun le => none ⟨v, hv, neighbors E s v, neighbors_nodup hn v, hmem, le⟩
    omega
  exact Nat.not_le.mpr hlt (sum_lower (fun v => (neighbors E s v).length) 6 s hlarge)

theorem low (hn : s.Nodup) (hs : ∀ x y, E x y → x ∈ s ∧ y ∈ s)
    (hne : s ≠ []) (hc : Counts E s) :
    ∃ v, v ∈ s ∧ ∃ ns : List V,
      ns.Nodup ∧ (∀ x, x ∈ ns ↔ E v x) ∧ ns.length ≤ 5 :=
  low_of_sum hn hs (degreeSum_lt hne hc)

end Xinghan.Euler
