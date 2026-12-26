import Cross

/-!
# 邻域链上的禁扇形

把轮心 v 的邻点依次排成 x ... y u [尾链]。若 x 连 u，且 x、y
各碰到尾链，便能在邻域内做出 K₄ 子式。连同轮心即得到 K₅。
-/

namespace Xinghan.Reduction

variable {V : Type} {G H : Graph V} {x y u v : V} {l r : List V}

def Consecutive (G : Graph V) (xs : List V) : Prop :=
  ∀ (a b : V) (p q : List V), xs = p ++ a :: b :: q → G.edge a b

theorem Consecutive.tail (h : Consecutive G (x :: l)) : Consecutive G l := by
  intro a b p q eq
  exact h a b (x :: p) q (by rw [eq]; rfl)

theorem Consecutive.first (h : Consecutive G (x :: y :: l)) : G.edge x y :=
  h x y [] l rfl

/-- 沿链走到 y，支撑只使用以 y 结尾的前缀，整条路径都避开 v。 -/
theorem prefix_walk {A : V → Prop} (path : Consecutive G (x :: (l ++ y :: r)))
    (sub : ∀ z, z ∈ x :: (l ++ [y]) → A z) (off : ∀ z, A z → z ≠ v) :
    Kempe.Walk (cut G v).edge A x y := by
  induction l generalizing x with
  | nil =>
    have ax := sub x List.mem_cons_self
    have ay := sub y (by simp)
    exact (Kempe.Walk.start (ok := A) ax).step (.inl ⟨path.first, off x ax, off y ay⟩) ay
  | cons z l ih =>
    have ax := sub x List.mem_cons_self
    have az := sub z (by simp)
    have rest := ih path.tail (fun i hi => sub i (List.mem_cons_of_mem _ hi))
    have start : Kempe.Walk (cut G v).edge A x z :=
      (Kempe.Walk.start (ok := A) ax).step (.inl ⟨path.first, off x ax, off z az⟩) az
    exact start.append rest

/-- 把整个非空尾链缩到一个点。 -/
theorem fold_chain (ne : r ≠ []) (nd : r.Nodup) (path : Consecutive G r) :
    ∃ H w, Folded G H (fun i => i ∈ r) w := by
  induction r with
  | nil => exact (ne rfl).elim
  | cons a r ih =>
    cases r with
    | nil =>
      have h := Folded.first G a
      have heq : (fun i => i = a) = (fun i => i ∈ [a]) := by funext i; simp
      rw [heq] at h
      exact ⟨_,_,h⟩
    | cons b r =>
      obtain ⟨na,nd'⟩ := List.nodup_cons.mp nd
      obtain ⟨H,w,h⟩ := ih (by simp) nd' path.tail
      have old := h.front b a List.mem_cons_self na (G.symm path.first)
      have hn := h.more old na
      have heq : (fun i => i ∈ b :: r ∨ i = a) = (fun i => i ∈ a :: b :: r) := by
        funext i
        apply propext
        exact Or.comm.trans List.mem_cons.symm
      rw [heq] at hn
      exact ⟨_,_,hn⟩

/-- 每一点的尾链邻居可以相同，也可以不同。尾链长度不受限制。 -/
theorem fan_forbidden {G : Graph V} {v x y u : V} {l r : List V}
    (pl : Planar G) (nd : (x :: (l ++ y :: u :: r)).Nodup)
    (sp : ∀ z, z ∈ x :: (l ++ y :: u :: r) → G.edge v z)
    (path : ∀ (a b : V) (p q : List V), x :: (l ++ y :: u :: r) = p ++ a :: b :: q → G.edge a b)
    (xu : G.edge x u) (xr : ∃ z ∈ r, G.edge x z) (yr : ∃ z ∈ r, G.edge y z) : False := by
  let L := x :: (l ++ [y])
  have split : x :: (l ++ y :: u :: r) = L ++ (u :: r) := by simp [L]
  have mx : x ∈ L := List.mem_cons_self
  have my : y ∈ L := by simp [L]
  have xy : x ≠ y := by
    intro eq
    exact (List.nodup_cons.mp nd).1 (by simp [eq])
  rw [split] at nd sp
  obtain ⟨_,tail,sep⟩ := List.nodup_append.mp nd
  obtain ⟨ur,nr⟩ := List.nodup_cons.mp tail
  have sL (i) (m : i ∈ L) := sp i (List.mem_append.mpr (.inl m))
  have sR (i) (m : i ∈ r) := sp i (List.mem_append.mpr (.inr (List.mem_cons_of_mem u m)))
  have off (i) (m : i ∈ L) : i ≠ v := by rintro rfl; exact G.irr _ (sL i m)
  have walk : Kempe.Walk (cut G v).edge (fun i => i ∈ L) x y :=
    prefix_walk (l := l) (r := u :: r) path (fun _ m => m) off
  obtain ⟨H,m,xy',keep⟩ := promote walk xy (off x mx)
  let P := fun i => i ∉ L ∨ i = x ∨ i = y ∨ i = v
  have kx : P x := .inr (.inl rfl)
  have ky : P y := .inr (.inr (.inl rfl))
  have ku : P u := .inl (fun h => sep u h u List.mem_cons_self rfl)
  have kv : P v := .inr (.inr (.inr rfl))
  have kr (z) (hz : z ∈ r) : P z :=
    .inl (fun h => sep z h z (List.mem_cons_of_mem u hz) rfl)
  have yu : G.edge y u := path y u (x :: l) r rfl
  have ne : r ≠ [] := by
    rintro h
    obtain ⟨z,hz,_⟩ := xr
    simp [h] at hz
  have uTail : ∃ z ∈ r, G.edge u z := by
    cases r with
    | nil => exact (ne rfl).elim
    | cons b rest => exact ⟨b,List.mem_cons_self,path u b L rest split⟩
  have chain : Consecutive H r := by
    intro a b p q eq
    have ma : a ∈ r := by simp [eq]
    have mb : b ∈ r := by simp [eq]
    apply keep a b (kr a ma) (kr b mb)
    apply path a b (L ++ (u :: p)) q
    rw [split,eq]
    simp
  obtain ⟨J,w,h⟩ := fold_chain ne nr chain
  have xv : x ∉ r := fun e => sep x mx x (List.mem_cons_of_mem u e) rfl
  have yv : y ∉ r := fun e => sep y my y (List.mem_cons_of_mem u e) rfl
  have vv : v ∉ r := fun e => G.irr _ (sR v e)
  have front (i) (pi : P i) (ni : i ∉ r) (hit : ∃ z ∈ r, G.edge i z) : J.edge i w := by
    obtain ⟨z,mz,e⟩ := hit
    exact J.symm (h.front z i mz ni (H.symm (keep i z pi (kr z mz) e)))
  have outer (i j) (pi : P i) (pj : P j) (ni : i ∉ r) (nj : j ∉ r) (e : G.edge i j) :
      J.edge i j :=
    h.outer i j ni nj (keep i j pi pj e)
  have vu := sp u (List.mem_append.mpr (.inr List.mem_cons_self))
  apply (pl J (.trans m h.minor)).1
  refine ⟨[v,x,y,u,w], rfl, ?_⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
  exact ⟨⟨outer _ _ kv kx vv xv (sL x mx), outer _ _ kv ky vv yv (sL y my),
      outer _ _ kv ku vv ur vu, front _ kv vv ⟨w,h.root,sR w h.root⟩⟩,
    ⟨h.outer x y xv yv xy', outer _ _ kx ku xv ur xu, front _ kx xv xr⟩,
    ⟨outer _ _ ky ku yv ur yu, front _ ky yv yr⟩,
    front _ ku ur uTail, fun _ bad => bad.elim⟩

end Xinghan.Reduction
