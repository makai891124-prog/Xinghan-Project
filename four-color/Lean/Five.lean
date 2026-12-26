import Closure

/-!
# 只需要合并一次就足够时

同一个归纳同时给出任意取子式始终有低度点的相应上界，
以及本工程禁子式定义上的无条件五色定理。
-/

namespace Xinghan.Reduction

variable {V : Type} {G : Graph V} {s t : List V} {v : V} {k : Nat}

/-- c 在邻域的读数被不足 k 项的表覆盖时可补中心。 -/
theorem fill_short (c : V → Fin k) (hc : Legal (cut G v) c)
    (l : List V) (lt : l.length < k)
    (seen : ∀ z, G.edge v z → c z ∈ l.map c) : Painted G (Fin k) := by
  classical
  apply Classical.byContradiction
  intro bad
  have all : List.finRange k ⊆ l.map c := by
    intro i _
    apply Classical.byContradiction
    intro no
    exact bad (restore_any hc (k := i) (fun z e h => no (h ▸ seen z e)))
  have h := (List.nodup_finRange k).length_le_of_subset all
  rw [List.length_finRange,List.length_map] at h
  omega

theorem nonedge (ht : Rim G v t) (large : 4 ≤ t.length) (ex : ¬ K5 G) :
    ∃ a b, G.edge v a ∧ G.edge v b ∧ a ≠ b ∧ ¬ G.edge a b := by
  apply Classical.byContradiction
  intro no
  have edges : t.Pairwise G.edge := by
    refine List.Pairwise.imp_of_mem ?_ ht.1
    intro a b ha hb ne
    exact Classical.byContradiction fun h =>
      no ⟨a,b,(ht.2 a).mp ha,(ht.2 b).mp hb,ne,h⟩
  have clique : (v :: t).Pairwise G.edge :=
    List.pairwise_cons.mpr ⟨fun a ha => (ht.2 a).mp ha,edges⟩
  exact ex ⟨(v :: t).take 5, by rw [List.length_take,List.length_cons]; omega,
    clique.sublist (List.take_sublist _ _)⟩

theorem palette_step (hs : Supports G s) (hk : 4 ≤ k)
    (ex : ¬ K5 G) (hv : v ∈ s) (ht : Rim G v t) (le : t.length ≤ k)
    (ih : ∀ H r, Minor G H → Supports H r → r.length < s.length → Painted H (Fin k)) :
    Painted G (Fin k) := by
  classical
  have lt : (s.erase v).length < s.length := by
    rw [List.length_erase_of_mem hv]
    have := List.length_pos_of_mem hv
    omega
  by_cases short : t.length < k
  · obtain ⟨c,hc⟩ := ih _ _ (cutMinor G v) (cut_support hs) lt
    exact fill_short c hc t short fun z vz => List.mem_map.mpr ⟨z,(ht.2 z).mpr vz,rfl⟩
  obtain ⟨a,b,va,vb,ab,gap⟩ := nonedge ht (by omega) ex
  have av : a ≠ v := by rintro rfl; exact G.irr _ va
  have sa := (List.mem_erase_of_ne av).mpr (hs.2 v a va).2
  obtain ⟨c,hc,eq⟩ := pull_any gap
    (ih _ _ (fuseMinor va vb ab) (image_support (cut_support hs) sa) lt)
  apply fill_short c hc (t.erase a)
  · rw [List.length_erase_of_mem ((ht.2 a).mpr va)]
    omega
  · intro z vz
    apply List.mem_map.mpr
    by_cases za : z = a
    · subst z
      exact ⟨b,(List.mem_erase_of_ne ab.symm).mpr ((ht.2 b).mpr vb),eq.symm⟩
    · exact ⟨z,(List.mem_erase_of_ne za).mpr ((ht.2 z).mpr vz),rfl⟩

theorem palette_bound (hs : Supports G s) (hk : 4 ≤ k)
    (ex : ∀ H, Minor G H → ¬ K5 H) (low : HereditaryLow G k) : Painted G (Fin k) := by
  suffices step : ∀ n : Nat, ∀ (H : Graph V) (r : List V), Minor G H →
      Supports H r → r.length = n → Painted H (Fin k) from
    step s.length G s (selfMinor G) hs rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro H r m hr len
    by_cases ne : r = []
    · refine ⟨fun _ => ⟨0,by omega⟩,?_⟩
      intro x y e
      have := (hr.2 x y e).1
      simp [ne] at this
    obtain ⟨u,hu,b,hb,le⟩ := low H r m hr ne
    exact palette_step hr hk (ex H m) hu hb le fun J w m' hw lt =>
      ih w.length (by omega) J w (.trans m m') hw rfl

/-- 对所有有限支撑的禁子式平面图，五色足够。 -/
theorem five_color (pl : Planar G) (hs : Supports G s) :
    ∃ c : V → Fin 5, ∀ x y, G.edge x y → c x ≠ c y :=
  palette_bound hs (by omega : 4 ≤ 5) (fun _ h => (pl _ h).1) (planar_low pl)

end Xinghan.Reduction
