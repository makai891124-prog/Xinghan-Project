import BitFiber

/-!
# 一个分量开关恰为一次 Kempe 换位

第一位相同的连通分量也是对应两种颜色的完整连通分量。
单步结论允许无限图。多步结论只要求两份实现有有限个不同的开关，
特别适用于固定点以外的顶点有有限支撑的情形。
-/

namespace Xinghan.BitFiber

open Xinghan.Boundary (Color)
open Xinghan.Kempe (Walk Two Link switchAt)
open Xinghan.Fixed (raiseBit)
open Classical

variable {V : Type} {E : V → V → Prop} {pin : V → Prop}
  {c d f : V → Color} {u v : V} {l : List V}

theorem two_mask (c : V → Color) (a : Bool) (v : V) :
    Two c (a,false) (a,true) v ↔ mask c v = a := by
  unfold Two mask
  cases c v with
  | mk b j => cases j <;> simp

theorem mask_along (h : Reach E c u v) : mask c u = mask c v := by
  induction h with
  | start => rfl
  | step _ e _ ih =>
    rcases e with e | e
    · exact ih.trans e.2
    · exact ih.trans e.2.symm

/-- 对应色对的完整分量只由第一位决定。 -/
theorem link_mask_iff (E : V → V → Prop) (c : V → Color) (u v : V) :
    Link E c (mask c u,false) (mask c u,true) u v ↔ Reach E c u v := by
  suffices h : ∀ a, mask c u = a →
      (Link E c (a,false) (a,true) u v ↔ Reach E c u v) from h _ rfl
  intro a root
  constructor
  · intro w
    induction w with
    | start => exact here _ _ _
    | step prev e ok ih =>
      have same := ((two_mask _ _ _).mp prev.ends).trans ((two_mask _ _ _).mp ok).symm
      refine ih.step ?_ trivial
      rcases e with e | e
      · exact .inl ⟨e,same⟩
      · exact .inr ⟨e,same.symm⟩
  · intro w
    induction w with
    | start => exact .start ((two_mask _ _ _).mpr root)
    | step prev e _ ih =>
      refine ih.step ?_ ((two_mask _ _ _).mpr ?_)
      · rcases e with e | e
        · exact .inl e.1
        · exact .inr e.1
      · exact (mask_along (prev.step e trivial)).symm.trans root

theorem mem_of_tag {i : Key E pin c} (h : tag E pin c v = some i) : i.val v := by
  unfold tag at h
  split at h
  · cases Option.some.inj h
    exact here _ _ _
  · contradiction

theorem flip_second (a : Color) (j : Bool) :
    change a (!j) = Kempe.flip (a.1,false) (a.1,true) (change a j) := by
  rcases a with ⟨b,k⟩
  cases k <;> cases j <;> simp [change,Kempe.flip]

/-- 任意方向改动一位，都等于从该分量中的一点出发做一次完整的双色交换。 -/
theorem bit_switch (i : Key E pin c) (σ τ : Key E pin c → Bool)
    (bit : τ i = !(σ i)) (same : ∀ j, j ≠ i → τ j = σ j) :
    ∃ u, ¬ pin u ∧
      (∀ v, Link E (realize E pin c σ) (mask c u,false) (mask c u,true) u v ↔ i.val v) ∧
      (∀ v, i.val v → ¬ pin v) ∧
      realize E pin c τ =
        switchAt E (realize E pin c σ) (mask c u,false) (mask c u,true) u := by
  obtain ⟨u,free,key⟩ := i.property
  have comp : ∀ v, Link E (realize E pin c σ) (mask c u,false) (mask c u,true) u v ↔
      i.val v := by
    intro v
    rw [key]
    exact link_mask_iff E (realize E pin c σ) u v
  refine ⟨u,free _ (here _ _ _),comp,?_,?_⟩
  · rw [key]
    exact free
  · funext v
    unfold switchAt
    by_cases h : i.val v
    · rw [Kempe.paint_in ((comp v).mpr h)]
      have path : Reach E c u v := by rwa [← key]
      rw [mask_along path]
      unfold realize
      rw [tag_of_mem i h, read, read, bit]
      exact flip_second _ _
    · rw [Kempe.paint_out (mt (comp v).mp h)]
      unfold realize
      cases mark : tag E pin c v with
      | none => rfl
      | some j =>
        have neq : j ≠ i := by
          rintro rfl
          exact h (mem_of_tag mark)
        rw [read, read, same j neq]

theorem raise_switch (i : Key E pin c) (σ : Key E pin c → Bool) (bit : σ i = false) :
    ∃ u, ¬ pin u ∧
      (∀ v, Link E (realize E pin c σ) (mask c u,false) (mask c u,true) u v ↔ i.val v) ∧
      (∀ v, i.val v → ¬ pin v) ∧
      realize E pin c (raiseBit i σ) =
        switchAt E (realize E pin c σ) (mask c u,false) (mask c u,true) u :=
  bit_switch i σ (raiseBit i σ) (by simp [raiseBit,bit])
    (fun j neq => by simp [raiseBit,neq])

/-- 从当前着色重新计算完整双色分量，且它不碰任何固定点。 -/
def Step (E : V → V → Prop) (pin : V → Prop) (d f : V → Color) : Prop :=
  ∃ u, ¬ pin u ∧
    (∀ v, Link E d (mask d u,false) (mask d u,true) u v → ¬ pin v) ∧
    f = switchAt E d (mask d u,false) (mask d u,true) u

/-- 有向的 n 次实际操作，起终点和每个中间状态都留在指定的 Cell 中。 -/
inductive Moves (E : V → V → Prop) (pin : V → Prop) (c : V → Color) :
    (V → Color) → (V → Color) → Nat → Prop
  | stay {d : V → Color} (hd : Cell E pin c d) : Moves E pin c d d 0
  | next {d g f : V → Color} {n : Nat} (hd : Cell E pin c d) (go : Step E pin d g)
      (tail : Moves E pin c g f n) : Moves E pin c d f (n+1)

theorem Cell.trans (hd : Cell E pin c d) (hf : Cell E pin d f) : Cell E pin c f :=
  ⟨hf.1,fun v h => (hf.2.1 v h).trans (hd.2.1 v h),hf.2.2.trans hd.2.2⟩

theorem Cell.rebase (hd : Cell E pin c d) (hf : Cell E pin c f) : Cell E pin d f :=
  ⟨hf.1,fun v h => (hf.2.1 v h).trans (hd.2.1 v h).symm,hf.2.2.trans hd.2.2.symm⟩

/-- 按给定的差异位表顺序逐位修正。表中重复的位只会被调整一次。 -/
theorem codes_connected (hd : Cell E pin c d) (σ τ : Key E pin d → Bool)
    (ids : List (Key E pin d)) (cover : ∀ i, σ i ≠ τ i → i ∈ ids) :
    ∃ n, n ≤ ids.length ∧ Moves E pin c (realize E pin d σ) (realize E pin d τ) n := by
  induction ids generalizing σ with
  | nil =>
    have eq : σ = τ := by
      funext i
      exact Classical.byContradiction fun ne => List.not_mem_nil (cover i ne)
    subst σ
    exact ⟨0,Nat.le_refl _,.stay (hd.trans (valid hd.1 τ))⟩
  | cons i ids ih =>
    by_cases eq : σ i = τ i
    · obtain ⟨n,bound,path⟩ := ih σ (by
        intro j diff
        exact (List.mem_cons.mp (cover j diff)).resolve_left (fun same => diff (same ▸ eq)))
      exact ⟨n,Nat.le_succ_of_le bound,path⟩
    · let ρ := fun j => if j = i then τ j else σ j
      have bit : ρ i = !(σ i) := by
        simp only [ρ, ↓reduceIte]
        cases e : σ i <;> cases b : τ i <;> simp [e,b] at eq ⊢
      have other : ∀ j, j ≠ i → ρ j = σ j := fun j ne => by simp [ρ,ne]
      have tail : ∀ j, ρ j ≠ τ j → j ∈ ids := by
        intro j diff
        have ne : j ≠ i := by
          rintro rfl
          exact diff (by simp [ρ])
        rw [other _ ne] at diff
        exact (List.mem_cons.mp (cover j diff)).resolve_left ne
      obtain ⟨n,bound,path⟩ := ih ρ tail
      obtain ⟨u,unpinned,comp,free,swap⟩ := bit_switch i σ ρ bit other
      have go : Step E pin (realize E pin d σ) (realize E pin d ρ) :=
        ⟨u,unpinned,fun v h => free v ((comp v).mp h),swap⟩
      exact ⟨n+1,Nat.succ_le_succ bound,.next (hd.trans (valid hd.1 σ)) go path⟩

/-- 即使图无限，只要两份着色的不同自由分量被一张有限表覆盖即可。 -/
theorem differing_keys_connected (hd : Cell E pin c d) (hf : Cell E pin c f)
    (ids : List (Key E pin d)) (cover : ∀ i, extract E pin d f i = true → i ∈ ids) :
    ∃ n, n ≤ ids.length ∧ Moves E pin c d f n := by
  have init : realize E pin d (fun _ => false) = d := by
    funext v
    unfold realize
    cases tag E pin d v <;> simp [read,change]
  have dest := recover hd.1 (hd.rebase hf)
  have path := codes_connected hd (fun _ => false) (extract E pin d f) ids (by
    intro i diff
    exact cover i (by cases h : extract E pin d f i <;> simp_all))
  rw [init,dest] at path
  exact path

/-- 有限支撑时，至多走自由分量个数那么多步。 -/
theorem cell_connected (support : ∀ u, ¬ pin u → u ∈ l)
    (hd : Cell E pin c d) (hf : Cell E pin c f) :
    ∃ n, Moves E pin c d f n := by
  obtain ⟨ids,_,all⟩ := key_table support E d
  obtain ⟨n,_,path⟩ := differing_keys_connected hd hf ids (fun i _ => all i)
  exact ⟨n,path⟩

/-! ## 步数下界

在同一层内，每一步只会影响一个自由分量。沿途记录这些分量，
便得到一张覆盖所有差异位的表。表中可以有重复。
-/

theorem Step.one_key (go : Step E pin d f) {b : V → Color} (same : mask d = mask b) :
    ∃ i : Key E pin b, ∀ v, d v ≠ f v → tag E pin b v = some i := by
  obtain ⟨u,_,free,rfl⟩ := go
  have comp : ∀ v, Link E d (mask d u,false) (mask d u,true) u v ↔ Reach E b u v := by
    intro v
    have eq : mono E d = mono E b := by unfold mono; rw [same]
    rw [link_mask_iff]
    unfold Reach
    rw [eq]
  have vacant : Free E pin b u := fun v h => free v ((comp v).mpr h)
  refine ⟨⟨Reach E b u,u,vacant,rfl⟩,fun v diff => tag_of_mem _ ?_⟩
  apply (comp v).mp
  exact Classical.byContradiction fun no => diff (Kempe.paint_out no).symm

theorem Moves.key_cover {n : Nat} (path : Moves E pin c d f n)
    {b : V → Color} (same : mask c = mask b) :
    ∃ ids : List (Key E pin b), ids.length = n ∧
      ∀ v, d v ≠ f v → ∃ i ∈ ids, tag E pin b v = some i := by
  induction path with
  | stay hd =>
    exact ⟨[],rfl,fun _ ne => (ne rfl).elim⟩
  | @next d g f n hd go _ ih =>
    obtain ⟨ids,len,cover⟩ := ih
    obtain ⟨i,hit⟩ := go.one_key (hd.2.2.trans same)
    refine ⟨i :: ids,congrArg Nat.succ len,?_⟩
    intro v diff
    by_cases moved : d v = g v
    · obtain ⟨j,mem,mark⟩ := cover v (moved ▸ diff)
      exact ⟨j,.tail _ mem,mark⟩
    · exact ⟨i,.head _,hit v moved⟩

theorem Moves.covers_difference {n : Nat} (path : Moves E pin c d f n)
    (hd : Cell E pin c d) (hf : Cell E pin c f) :
    ∃ ids : List (Key E pin d), ids.length = n ∧
      ∀ i, extract E pin d f i = true → i ∈ ids := by
  obtain ⟨ids,len,cover⟩ := path.key_cover hd.2.2.symm
  refine ⟨ids,len,fun i hit => ?_⟩
  obtain ⟨v,_,mark⟩ := represented i
  have diff : d v ≠ f v := by
    intro eq
    have h := bit_at hd.1 (hd.rebase hf) v
    simp [mark,read,hit,difference,eq] at h
  obtain ⟨j,mem,eq⟩ := cover v diff
  exact Option.some.inj (eq.symm.trans mark) ▸ mem

/-- 任意图都适用。有限步可达恰好等价于两份实现只在有限多个自由分量上不同。 -/
theorem moves_iff_finite (hd : Cell E pin c d) (hf : Cell E pin c f) :
    (∃ n, Moves E pin c d f n) ↔
      ∃ ids : List (Key E pin d), ∀ i, extract E pin d f i = true → i ∈ ids := by
  constructor
  · rintro ⟨n,path⟩
    obtain ⟨ids,_,cover⟩ := path.covers_difference hd hf
    exact ⟨ids,cover⟩
  · rintro ⟨ids,cover⟩
    obtain ⟨n,_,path⟩ := differing_keys_connected hd hf ids cover
    exact ⟨n,path⟩

/-- 对仅允许上述保留第一位的交换，最短步数就是差异分量数。 -/
theorem minimum_steps (hd : Cell E pin c d) (hf : Cell E pin c f)
    (ids : List (Key E pin d)) (nd : ids.Nodup)
    (exactly : ∀ i, i ∈ ids ↔ extract E pin d f i = true) :
    Moves E pin c d f ids.length ∧
      ∀ n, Moves E pin c d f n → ids.length ≤ n := by
  have lower : ∀ n, Moves E pin c d f n → ids.length ≤ n := by
    intro n path
    obtain ⟨js,len,cover⟩ := path.covers_difference hd hf
    rw [← len]
    exact nd.length_le_of_subset (fun {i} h => cover i ((exactly i).mp h))
  obtain ⟨n,bound,path⟩ := differing_keys_connected hd hf ids (fun i => (exactly i).mpr)
  exact ⟨Nat.le_antisymm bound (lower _ path) ▸ path,lower⟩

end Xinghan.BitFiber
