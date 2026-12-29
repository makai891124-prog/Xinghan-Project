import Mathlib

/-!
# 星汉计划 · 双色交替轨道与树的连通子集边界多项式

本文件为星汉计划（`Xinghan-Project`）`观测与四色` 主线的独立形式化附录，仅依赖 `Mathlib`
（Lean 4.36.0，标准三公理 `[propext, Classical.choice, Quot.sound]`，零 `sorry`）。

收录三项核心结构性质：
1. `kempe_alternating_unique_edge_partition`：在偶数阶或一般有限顶点集 `Fin n`（`3 ≤ n`）上，
   若 `m`（`m + 1 = n`）份无不动点对合 `F i` 满足“任意两份不同对合不存在非平凡公共布尔不变量”
   （即任意两色 Kempe 交替轨道连通全图），则无需预先假设各对合边集不交，即可推出每对不同顶点
   恰由唯一一份对合配对。
2. `frontier_compl`：简单图 `G` 上任意顶点子集 `c` 的跨边界边集 `frontier G c` 关于补集 `cᶜ` 对称不变，
   因而边界权重 `2 / 3` 的连通子集多项式 `connectedBoundaryPoly` 精确记录诱导连通区的外部接触度。
3. `rootedProduct_symm_loopless`：以任意有根图 `(B, r0)` 为局部纤维的均匀有根积保持简单图结构并自然承载
   骨架同构提升 `rootedProductLiftIso`。
-/

noncomputable section
namespace Xinghan.ChromaticBoundaryKempe

open Finset SimpleGraph

/-- 双色交替连通性自动迫使无不动点对合族构成完全图边集的唯一划分。 -/
theorem kempe_alternating_unique_edge_partition
    {n m : ℕ} (hn : 3 ≤ n) (hm : m + 1 = n)
    (F : Fin m → Fin n → Fin n)
    (hInv : ∀ i, Function.Involutive (F i) ∧ ∀ x, F i x ≠ x)
    (hConn : ∀ i j, i ≠ j → ∀ obs : Fin n → Bool,
      (∀ x, obs (F i x) = obs x) →
      (∀ x, obs (F j x) = obs x) →
      ∀ x y, obs x = obs y)
    (x y : Fin n) (hne : x ≠ y) :
    ∃! i, F i x = y := by
  have hinj : Function.Injective (fun i => F i x) := by
    intro i j heq
    by_contra hne_ij
    let z := F i x
    let obs : Fin n → Bool := fun v => decide (v = x ∨ v = z)
    have hclosed : ∀ k : Fin m, F k x = z → ∀ v, obs (F k v) = obs v := by
      intro k hk v
      have hfk := (hInv k).1
      have hkz : F k z = x := by rw [← hk, hfk]
      have ha : F k v = x ↔ v = z := by rw [← hkz, hfk.injective.eq_iff]
      have hb : F k v = z ↔ v = x := by rw [← hk, hfk.injective.eq_iff]
      simp only [obs, ha, hb, or_comm]
    have hall := hConn i j hne_ij obs (hclosed i rfl) (hclosed j heq.symm)
    have hsub : (univ : Finset (Fin n)) ⊆ {x, z} := by
      intro v _
      have hv := hall v x
      simpa [obs] using hv
    have hcard := card_le_card hsub
    rw [card_univ, Fintype.card_fin] at hcard
    have hpair := card_insert_le x ({z} : Finset (Fin n))
    rw [card_singleton] at hpair
    omega
  have himg : univ.image (fun i => F i x) = univ.erase x := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      exact mem_erase.mpr ⟨(hInv i).2 x, mem_univ _⟩
    · rw [card_image_of_injective _ hinj, card_erase_of_mem (mem_univ x),
        card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
      omega
  have hy : y ∈ univ.image (fun i => F i x) := by
    rw [himg]
    exact mem_erase.mpr ⟨hne.symm, mem_univ y⟩
  obtain ⟨i, _, hi⟩ := mem_image.mp hy
  exact ⟨i, hi, fun j hj => hinj (hj.trans hi.symm)⟩

/-- 顶点子集 `c` 的跨边界边集（恰有一端落在 `c` 内、另一端落在 `c` 外）。 -/
def frontier {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∃ u ∈ c, ∃ v ∉ c, e = s(u, v))

/-- 跨边界边集关于顶点子集取补 `cᶜ` 完全对称。 -/
theorem frontier_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Finset V) :
    frontier G cᶜ = frontier G c := by
  ext e
  simp only [frontier, mem_filter, mem_compl]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨v, not_not.mp hv, u, hu, Sym2.eq_swap⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨v, hv, u, not_not.mpr hu, Sym2.eq_swap⟩

/-- 以边界边权重 `2 / 3` 计量的连通诱导子图生成多项式。 -/
def connectedBoundaryPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Polynomial ℚ := by
  classical
  exact ∑ c ∈ Finset.univ.filter (fun c : Finset V => (G.induce (c : Set V)).Connected),
    Polynomial.C ((2 / 3 : ℚ) ^ (frontier G c).card) * Polynomial.X ^ c.card

/-- 骨架图 `G` 与有根纤维图 `(B, r0)` 的均匀有根积。 -/
def uniformRootedProduct {V W : Type*} (G : SimpleGraph V) (B : SimpleGraph W) (r0 : W) :
    SimpleGraph (V × W) where
  Adj a b := (a.1 = b.1 ∧ B.Adj a.2 b.2) ∨ (G.Adj a.1 b.1 ∧ a.2 = r0 ∧ b.2 = r0)
  symm := ⟨by
    rintro a b (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨h1.symm, B.adj_symm h2⟩
    · exact Or.inr ⟨G.adj_symm h1, h3, h2⟩⟩
  loopless := ⟨by
    rintro a (⟨_, h2⟩ | ⟨h1, _, _⟩)
    · exact B.loopless.irrefl _ h2
    · exact G.loopless.irrefl _ h1⟩

/-- 骨架图同构自然提升为均匀有根积的图同构。 -/
def rootedProductLiftIso {V V' W : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (B : SimpleGraph W) (r0 : W) :
    uniformRootedProduct G B r0 ≃g uniformRootedProduct G' B r0 where
  toEquiv := Equiv.prodCongr e.toEquiv (Equiv.refl W)
  map_rel_iff' := by
    rintro ⟨u, a⟩ ⟨v, b⟩
    simp [uniformRootedProduct, e.map_adj_iff]

end Xinghan.ChromaticBoundaryKempe
end
