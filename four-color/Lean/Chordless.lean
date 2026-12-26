import Hub

/-!
# 临界图中的五轮没有弦

若一条弦存在，弦和轮心组成三角形。禁 K₅ 子式迫使该三角形
分开两侧邻点。沿团可以无损拼接，与最小反例的临界性矛盾。
-/

namespace Xinghan.Reduction

variable {V : Type} {G : Graph V} {v p q r s t x y : V}
  {l : List V} {K A : V → Prop}

def partGraph (G : Graph V) (A : V → Prop) : Graph V where
  edge i j := G.edge i j ∧ A i ∧ A j
  symm e := ⟨G.symm e.1, e.2.2, e.2.1⟩
  irr i e := G.irr i e.1

theorem active_part (h : Boundary.Active (partGraph G A).edge x) : A x := by
  obtain ⟨j,e|e⟩ := h
  · exact e.2.1
  · exact e.2.2

theorem part_support [DecidableEq V] (sup : Supports G l) (hx : ¬ A x) :
    Supports (partGraph G A) (l.erase x) := by
  refine ⟨sup.1.erase x, ?_⟩
  rintro i j ⟨e,ai,aj⟩
  have ix : i ≠ x := fun eq => hx (eq ▸ ai)
  have jx : j ≠ x := fun eq => hx (eq ▸ aj)
  exact ⟨(List.mem_erase_of_ne ix).mpr (sup.2 i j e).1,
    (List.mem_erase_of_ne jx).mpr (sup.2 i j e).2⟩

/-- 删去一个团以后有两点互不可达，即可分成两个较小的支撑。
    两侧可达性只针对删团图，公共边在两侧均保留。 -/
theorem split_of_clique_gap (sup : Supports G l)
    (clique : ∀ i j, K i → K j → i ≠ j → G.edge i j)
    (mx : x ∈ l) (my : y ∈ l) (nx : ¬ K x) (ny : ¬ K y)
    (gap : ¬ Kempe.Walk G.edge (fun i => ¬ K i) x y) : Split G l := by
  classical
  let S := Kempe.Walk G.edge (fun i => ¬ K i) x
  let L := fun i => K i ∨ S i
  let R := fun i => ¬ S i
  have left : ¬ L y := fun h => h.elim ny gap
  have right : ¬ R x := fun h => h (.start nx)
  have common (i : V) (a : Boundary.Seam (partGraph G L).edge (partGraph G R).edge i) :
      K i ∧ L i ∧ R i := by
    have li := active_part a.1
    have ri := active_part a.2
    exact ⟨li.resolve_right ri, li, ri⟩
  have step {i j : V} (si : S i) (e : G.edge i j) : L j := by
    by_cases kj : K j
    · exact .inl kj
    · exact .inr (si.step (.inl e) kj)
  have pos := List.length_pos_of_mem mx
  refine ⟨partGraph G L,partGraph G R,l.erase y,l.erase x,
    part_support sup left,part_support sup right,?_,?_,?_,?_⟩
  · rw [List.length_erase_of_mem my]
    omega
  · rw [List.length_erase_of_mem mx]
    omega
  · intro i j
    constructor
    · intro e
      by_cases si : S i
      · exact .inl ⟨e,.inr si,step si e⟩
      by_cases sj : S j
      · exact .inl ⟨e,step sj (G.symm e),.inr sj⟩
      · exact .inr ⟨e,si,sj⟩
    · exact fun h => h.elim (fun e => e.1) (fun e => e.1)
  · intro i j hi hj ne
    obtain ⟨ki,li,ri⟩ := common i hi
    obtain ⟨kj,lj,rj⟩ := common j hj
    have e := clique i j ki kj ne
    exact ⟨⟨e,li,lj⟩,⟨e,ri,rj⟩⟩

theorem Critical.avoiding_clique (h : Critical G l)
    (clique : ∀ i j, K i → K j → i ≠ j → G.edge i j)
    (mx : x ∈ l) (my : y ∈ l) (nx : ¬ K x) (ny : ¬ K y) :
    Kempe.Walk G.edge (fun i => ¬ K i) x y :=
  Classical.byContradiction fun gap => h.no_split
    (split_of_clique_gap h.supp clique mx my nx ny gap)

theorem avoid_to_cut (w : Kempe.Walk G.edge A x y) (off : ∀ i, A i → i ≠ v) :
    Kempe.Walk (cut G v).edge A x y := by
  induction w with
  | start h => exact .start h
  | step u e hz ih =>
    exact ih.step (.inl ⟨undirect e,off _ u.ends,off _ hz⟩) hz

/-- 对任意轮上三角形 v,p,r，临界图要求任意其余支撑点之间有避开三者的路。 -/
theorem Critical.outside_triangle (h : Critical G l)
    (vp : G.edge v p) (vr : G.edge v r) (pr : G.edge p r)
    (mx : x ∈ l) (my : y ∈ l)
    (nx : x ≠ v ∧ x ≠ p ∧ x ≠ r) (ny : y ≠ v ∧ y ≠ p ∧ y ≠ r) :
    Kempe.Walk (cut G v).edge (fun i => ¬ (i = v ∨ i = p ∨ i = r)) x y := by
  let K := fun i => i = v ∨ i = p ∨ i = r
  have clique : ∀ i j, K i → K j → i ≠ j → G.edge i j := by
    rintro i j (rfl|rfl|rfl) (rfl|rfl|rfl) ne
    · exact (ne rfl).elim
    · exact vp
    · exact vr
    · exact G.symm vp
    · exact (ne rfl).elim
    · exact pr
    · exact G.symm vr
    · exact G.symm pr
    · exact (ne rfl).elim
  have kx : ¬ K x := by simpa [K] using nx
  have ky : ¬ K y := by simpa [K] using ny
  exact avoid_to_cut (h.avoiding_clique clique mx my kx ky) (fun _ n e => n (.inl e))

theorem Critical.no_hub_chord (h : Critical G l) (pl : Planar G)
    (rim : Rim G v [p,q,r,s,t])
    (pq : G.edge p q) (qr : G.edge q r) (rs : G.edge r s)
    (st : G.edge s t) (tp : G.edge t p) : ¬ G.edge p r := by
  intro chord
  obtain ⟨⟨npq,pr,ps,_⟩,⟨nqr,qs,qt⟩,⟨nrs,rt⟩,_⟩ :
      (p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ p ≠ t) ∧ (q ≠ r ∧ q ≠ s ∧ q ≠ t) ∧
        (r ≠ s ∧ r ≠ t) ∧ s ≠ t := by simpa [List.nodup_cons] using rim.1
  have vp := (rim.2 p).mp (by simp)
  have vq := (rim.2 q).mp (by simp)
  have vr := (rim.2 r).mp (by simp)
  have vs := (rim.2 s).mp (by simp)
  have vt := (rim.2 t).mp (by simp)
  have sv : s ≠ v := by rintro rfl; exact G.irr _ vs
  have qv : q ≠ v := by rintro rfl; exact G.irr _ vq
  have nc := five_noncrossing pl vr vs vt vp vq rs st tp pq qr
    rt pr.symm ps.symm qs.symm qt.symm
  have walk := h.outside_triangle vp vr chord (h.supp.2 _ _ vs).2 (h.supp.2 _ _ vq).2
    ⟨sv,ps.symm,nrs.symm⟩ ⟨qv,npq.symm,nqr⟩
  exact edge_blocks_across nc vp vr chord
    (fun h' => h' (.inr (.inl rfl))) (fun h' => h' (.inr (.inr rfl))) walk

/-- 每一种起点都能得到指定重复色对下的干扰着色。 -/
theorem Critical.hub_forced (h : Critical G l) (pl : Planar G)
    (rim : Rim G v [p,q,r,s,t])
    (pq : G.edge p q) (qr : G.edge q r) (rs : G.edge r s)
    (st : G.edge s t) (tp : G.edge t p) :
    HubWitness G v p q r s t :=
  h.hub_witness pl rim pq qr rs st tp (h.no_hub_chord pl rim pq qr rs st tp)

/-- 旋转起点得到五个不同的存在命题。它们的着色见证不必相同。 -/
theorem Critical.hub_all (h : Critical G l) (pl : Planar G)
    (rim : Rim G v [p,q,r,s,t])
    (pq : G.edge p q) (qr : G.edge q r) (rs : G.edge r s)
    (st : G.edge s t) (tp : G.edge t p) :
    HubWitness G v p q r s t ∧ HubWitness G v q r s t p ∧
    HubWitness G v r s t p q ∧ HubWitness G v s t p q r ∧ HubWitness G v t p q r s := by
  have a := turn_five_rim rim
  have b := turn_five_rim a
  have d := turn_five_rim b
  have e := turn_five_rim d
  exact ⟨h.hub_forced pl rim pq qr rs st tp, h.hub_forced pl a qr rs st tp pq,
    h.hub_forced pl b rs st tp pq qr, h.hub_forced pl d st tp pq qr rs,
    h.hub_forced pl e tp pq qr rs st⟩

end Xinghan.Reduction
