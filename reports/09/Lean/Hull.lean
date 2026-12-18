import Fee
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# From limiting two-point prices to half the perimeter

The limiting pair function may be any cost additive along Euclidean segments.
Only the fee cone is used in the cut estimates. Intersections of the two diagonals
control the cost of inserting a new boundary vertex. A convexity argument then
allows every point of the convex hull, including repetitions, to be added.
-/

noncomputable section

open Filter
open scoped Topology

namespace Fourth

/-- Successive diagonals meet as in a convex cyclic order, rooted at `a`. -/
inductive CrossingFan (a : ℂ) : List ℂ → Prop
  | point : CrossingFan a []
  | edge (x : ℂ) : CrossingFan a [x]
  | insert {x b : ℂ} {ys : List ℂ} (tail : CrossingFan a (b :: ys))
      (cross : ∀ y ∈ ys, ∃ p, p ∈ segment ℝ a b ∧ p ∈ segment ℝ x y) :
      CrossingFan a (x :: b :: ys)

/-- Boundary vertices belong to the sample, which lies in their convex hull. -/
structure Presents (xs : List ℂ) (a : ℂ) (tail : List ℂ) : Prop where
  fan : CrossingFan a tail
  sub : a :: tail ⊆ xs
  cover : ∀ x ∈ xs, x ∈ convexHull ℝ {z | z ∈ a :: tail}

/-- Cost of a path starting at `b`, following the list and returning to `a`. -/
def returnCost (D : ℂ → ℂ → ℝ) (a b : ℂ) : List ℂ → ℝ
  | [] => D b a
  | x :: xs => D b x + returnCost D a x xs

/-- Half the cost of traversing the closed walk, with edge cost `D`. -/
def halfCost (D : ℂ → ℂ → ℝ) (a : ℂ) (tail : List ℂ) : ℝ := returnCost D a a tail / 2

/-- Euclidean length of a polygonal path starting at `b` and returning to `a`. -/
def returnLength := returnCost dist

/-- Half the ordinary length of the closed walk. A single edge is traversed twice. -/
def halfPerim := halfCost dist

namespace Hull

section Charges
variable {X : Type} {g : List X → ℝ} {u v : List X} {a : X}

private theorem mono (hg : IsFee g) (hs : u ⊆ v) : g u ≤ g v := by
  induction hg with
  | atom q =>
    unfold cut
    split
    · next h =>
      obtain ⟨x, hx, y, hy, hxy⟩ := h
      rw [ite_eq_left ⟨x, hs hx, y, hs hy, hxy⟩]
    · split <;> norm_num
  | zero => exact le_rfl
  | add _ _ h k => exact add_le_add h k
  | scale r hr _ h => exact mul_le_mul_of_nonneg_left h hr
  | lim _ ht h => exact le_of_tendsto_of_tendsto' (ht u) (ht v) h

private theorem same (hg : IsFee g) (hs : ∀ x, x ∈ u ↔ x ∈ v) : g u = g v :=
  le_antisymm (mono hg fun {x} h => (hs x).mp h) (mono hg fun {x} h => (hs x).mpr h)

private theorem single (hg : IsFee g) (x : X) : g [x] = 0 := by
  induction hg with
  | atom q => simp [cut]
  | zero => rfl
  | add _ _ h k => simp [h, k]
  | scale _ _ _ h => simp [h]
  | lim _ ht h =>
    exact tendsto_nhds_unique (ht [x]) (by simp_rw [h]; exact tendsto_const_nhds)

/-- Marginal cost of inserting a point. -/
private def gain (g : List X → ℝ) (x : X) (l : List X) := g (x :: l) - g l

private theorem cut_anchor (q : X → Bool) (ha : a ∈ u) :
    cut q u = if ∀ z ∈ u, q z = q a then 0 else 1 := by
  classical
  unfold cut
  split
  · next h =>
    obtain ⟨x, hx, y, hy, hxy⟩ := h
    exact (ite_eq_right (fun h => hxy ((h x hx).trans (h y hy).symm))).symm
  · next h =>
    exact (ite_eq_left (fun z hz => by_contra fun e => h ⟨z, hz, a, ha, e⟩)).symm

private theorem gain_cut (q : X → Bool) (x : X) (ha : a ∈ u) :
    gain (cut q) x u = if q x ≠ q a ∧ ∀ z ∈ u, q z = q a then 1 else 0 := by
  classical
  rw [gain, cut_anchor q (List.mem_cons_of_mem x ha), cut_anchor q ha]
  by_cases h : q x = q a <;> by_cases k : ∀ z ∈ u, q z = q a <;>
    simp [h, k]
  simp only [ite_eq_left k, sub_zero]

private theorem diminishing (hg : IsFee g) (x : X) (ha : a ∈ u) (hs : u ⊆ v) :
    gain g x v ≤ gain g x u := by
  classical
  induction hg with
  | atom q =>
    rw [gain_cut q x (hs ha), gain_cut q x ha]
    split
    · next h => rw [ite_eq_left ⟨h.1, fun z hz => h.2 z (hs hz)⟩]
    · split <;> norm_num
  | zero => exact le_rfl
  | add _ _ h k => unfold gain at *; linarith
  | scale r hr _ h =>
    unfold gain at *
    simpa only [mul_sub] using mul_le_mul_of_nonneg_left h hr
  | lim _ ht h =>
    exact le_of_tendsto_of_tendsto' ((ht _).sub (ht _)) ((ht _).sub (ht _)) h

/-- The only penalty for a third point is half of a triangle defect. -/
private theorem gain_pair (hg : IsFee g) (a x b : X) :
    gain g x [a,b] = (g [a,x] + g [x,b] - g [a,b]) / 2 := by
  induction hg with
  | atom q =>
    rw [gain_cut q x (List.mem_cons_self (a := a) (l := [b])),
      cut_anchor q (List.mem_cons_self (a := a) (l := [x])),
      cut_anchor q (List.mem_cons_self (a := x) (l := [b])),
      cut_anchor q (List.mem_cons_self (a := a) (l := [b]))]
    cases ha : q a <;> cases hx : q x <;> cases hb : q b <;> norm_num [ha, hx, hb]
  | zero => norm_num [gain]
  | add _ _ h k => unfold gain at *; linarith
  | scale r hr _ h => unfold gain at *; rw [← mul_sub, h]; ring
  | lim _ ht h =>
    apply tendsto_nhds_unique ((ht _).sub (ht _))
    exact (((ht _).add (ht _)).sub (ht _)).div_const 2 |>.congr fun n => (h n).symm

/-- A binary row can lose the marginal cost of x on inserting y only if it
alternates around a,x,b,y. Such a row fails one of the two segment tests at p. -/
private theorem cross_bound (hg : IsFee g) (a b x y p : X) (ys : List X) :
    gain g x (a :: b :: ys) - gain g x (a :: b :: y :: ys) ≤
    gain g p [a,b] + gain g p [x,y] := by
  classical
  induction hg with
  | atom q =>
    rw [gain_cut q x (List.mem_cons_self (a := a) (l := b :: ys)),
      gain_cut q x (List.mem_cons_self (a := a) (l := b :: y :: ys)),
      gain_cut q p (List.mem_cons_self (a := a) (l := [b])),
      gain_cut q p (List.mem_cons_self (a := x) (l := [y]))]
    simp only [List.forall_mem_cons, true_and, eq_self]
    by_cases h : ∀ z ∈ ys, q z = q a
    · simp [show (∀ z ∈ ys, q z = q a) ↔ True from iff_true_intro h]
      cases ha : q a <;> cases hx : q x <;> cases hb : q b <;>
        cases hy : q y <;> cases hp : q p <;> norm_num
    · simp [h]
      split <;> split <;> norm_num
  | zero => norm_num [gain]
  | add _ _ h k => unfold gain at *; linarith
  | scale r hr _ h =>
    unfold gain at *
    simpa only [mul_sub, mul_add] using mul_le_mul_of_nonneg_left h hr
  | lim _ ht h =>
    exact le_of_tendsto_of_tendsto'
      (((ht _).sub (ht _)).sub ((ht _).sub (ht _)))
      (((ht _).sub (ht _)).add ((ht _).sub (ht _))) h

end Charges

variable {f : ℕ → List ℂ → ℝ} {D : ℂ → ℂ → ℝ} (hf : ∀ n, IsFee (f n))
  (hd : ∀ x y : ℂ, Tendsto (fun n => f n [x,y]) atTop (𝓝 (D x y)))

include hf hd

private theorem pair_limit (a x b : ℂ) :
    Tendsto (fun n => gain (f n) x [a,b]) atTop
      (𝓝 ((D a x + D x b - D a b) / 2)) := by
  simp_rw [fun n => gain_pair (hf n)]
  exact (((hd a x).add (hd x b)).sub (hd a b)).div_const 2

variable (hD : ∀ a p b : ℂ, p ∈ segment ℝ a b → D a p + D p b = D a b)
include hD

private theorem segment_limit {a x b : ℂ} (hx : x ∈ segment ℝ a b) :
    Tendsto (fun n => gain (f n) x [a,b]) atTop (𝓝 0) := by
  simpa only [hD a x b hx, sub_self, zero_div] using pair_limit hf hd a x b

private theorem insert_limit (a x b : ℂ) (ys : List ℂ)
    (hc : ∀ y ∈ ys, ∃ p, p ∈ segment ℝ a b ∧ p ∈ segment ℝ x y) :
    Tendsto (fun n => gain (f n) x (a :: b :: ys)) atTop
      (𝓝 ((D a x + D x b - D a b) / 2)) := by
  induction ys with
  | nil => exact pair_limit hf hd a x b
  | cons y ys ih =>
    obtain ⟨p,hp,hq⟩ := hc y List.mem_cons_self
    have ht := ih fun z hz => hc z (List.mem_cons_of_mem y hz)
    have hl := ht.sub ((segment_limit hf hd hD hp).add (segment_limit hf hd hD hq))
    rw [add_zero, sub_zero] at hl
    apply hl.squeeze ht
    · intro n
      exact sub_le_comm.mp (cross_bound (hf n) a b x y p ys)
    · intro n
      exact diminishing (hf n) x List.mem_cons_self (by
        intro z hz
        simp only [List.mem_cons] at hz ⊢
        tauto)

private theorem fan_limit {a : ℂ} {tail : List ℂ} (h : CrossingFan a tail) :
    Tendsto (fun n => f n (a :: tail)) atTop (𝓝 (halfCost D a tail)) := by
  induction h with
  | point =>
    have zero : D a a = 0 := by linarith only [hD a a a (left_mem_segment ℝ a a)]
    simp only [halfCost, returnCost, zero, zero_div, fun n => single (hf n)]
    exact tendsto_const_nhds
  | edge x =>
    have e : halfCost D a [x] = D a x := by
      have symm : D x a = D a x := by
        apply tendsto_nhds_unique (hd x a)
        apply (hd a x).congr
        intro n
        exact same (hf n) (fun z => by simp [or_comm])
      simp only [halfCost, returnCost, symm]
      ring
    rw [e]
    exact hd a x
  | @insert x b ys _ hc ih =>
    have e : halfCost D a (x :: b :: ys) =
        (D a x + D x b - D a b) / 2 + halfCost D a (b :: ys) := by
      simp only [halfCost, returnCost]
      ring
    rw [e]
    apply ((insert_limit hf hd hD a x b ys hc).add ih).congr
    intro n
    rw [gain, sub_add_cancel]
    exact same (hf n) (fun z => by simp only [List.mem_cons]; tauto)

omit hd hD in
private theorem join_limit {u : List ℂ} {a x : ℂ} {r : ℝ}
    (ha : a ∈ u) (hu : Tendsto (fun n => f n u) atTop (𝓝 r))
    (hx : Tendsto (fun n => f n (x :: u)) atTop (𝓝 r))
    {v : List ℂ} (hs : u ⊆ v) (hv : Tendsto (fun n => f n v) atTop (𝓝 r)) :
    Tendsto (fun n => f n (x :: v)) atTop (𝓝 r) := by
  have hm := (hx.sub hu).add hv
  rw [sub_self, zero_add] at hm
  apply hv.squeeze hm
  · exact fun n => mono (hf n) (List.subset_cons_of_subset _ (List.Subset.refl _))
  · intro n
    exact sub_le_iff_le_add.mp (diminishing (hf n) x ha hs)

/-- Points with zero limiting marginal cost form a convex set. -/
private theorem inside_limit {u : List ℂ} {a : ℂ} {r : ℝ} (ha : a ∈ u)
    (hu : Tendsto (fun n => f n u) atTop (𝓝 r)) {x : ℂ}
    (hx : x ∈ convexHull ℝ {z | z ∈ u}) :
    Tendsto (fun n => f n (x :: u)) atTop (𝓝 r) := by
  let T := {p | Tendsto (fun n => f n (p :: u)) atTop (𝓝 r)}
  have sub : {z | z ∈ u} ⊆ T := by
    intro p hp
    change p ∈ u at hp
    apply hu.congr
    intro n
    apply same (hf n)
    intro z
    simp only [List.mem_cons]
    exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ hp) id⟩
  have cv : Convex ℝ T := by
    apply convex_iff_segment_subset.mpr
    intro p hp q hq z hz
    have ht := join_limit hf ha hu hp (List.subset_cons_of_subset q (List.Subset.refl _)) hq
    have hm := (segment_limit hf hd hD hz).add ht
    rw [zero_add] at hm
    apply hu.squeeze hm
    · exact fun n => mono (hf n) (List.subset_cons_of_subset _ (List.Subset.refl _))
    · intro n
      apply le_trans (b := f n (z :: p :: q :: u))
      · exact mono (hf n) (by
          intro w hw
          simp only [List.mem_cons] at hw ⊢
          tauto)
      · exact sub_le_iff_le_add.mp (diminishing (hf n) z (a := p) List.mem_cons_self
          (by simp))
  exact convexHull_min sub cv hx

private theorem extend_limit {u : List ℂ} {a : ℂ} {r : ℝ} (ha : a ∈ u)
    (hu : Tendsto (fun n => f n u) atTop (𝓝 r)) (v : List ℂ)
    (hs : ∀ x ∈ v, x ∈ convexHull ℝ {z | z ∈ u}) :
    Tendsto (fun n => f n (v ++ u)) atTop (𝓝 r) := by
  induction v with
  | nil => exact hu
  | cons x v ih =>
    exact join_limit hf ha hu (inside_limit hf hd hD ha hu (hs x List.mem_cons_self))
      (List.subset_append_right _ _) (ih fun z hz => hs z (List.mem_cons_of_mem x hz))

end Hull

/-- Convergence for any geometric presentation, with no restriction on the
order, repetitions or interior points of the input list. -/
theorem tendsto_hull_of_additive {f : ℕ → List ℂ → ℝ} {D : ℂ → ℂ → ℝ} (hf : ∀ n, IsFee (f n))
    (hd : ∀ x y : ℂ, Tendsto (fun n => f n [x,y]) atTop (𝓝 (D x y)))
    (hD : ∀ a p b : ℂ, p ∈ segment ℝ a b → D a p + D p b = D a b)
    {xs : List ℂ} {a : ℂ} {tail : List ℂ} (h : Presents xs a tail) :
    Tendsto (fun n => f n xs) atTop (𝓝 (halfCost D a tail)) := by
  have ht := Hull.fan_limit hf hd hD h.fan
  apply (Hull.extend_limit hf hd hD List.mem_cons_self ht xs h.cover).congr
  intro n
  apply Hull.same (hf n)
  intro z
  rw [List.mem_append]
  exact ⟨fun hz => hz.elim id (fun e => h.sub e), Or.inl⟩

/-- Euclidean pair convergence for a sample with a specified presentation. -/
theorem tendsto_hull {f : ℕ → List ℂ → ℝ} (hf : ∀ n, IsFee (f n))
    (hd : ∀ x y : ℂ, Tendsto (fun n => f n [x,y]) atTop (𝓝 (dist x y)))
    {xs : List ℂ} {a : ℂ} {tail : List ℂ} (h : Presents xs a tail) :
    Tendsto (fun n => f n xs) atTop (𝓝 (halfPerim a tail)) :=
  tendsto_hull_of_additive hf hd (fun _ _ _ hp => dist_add_dist_of_mem_segment hp) h

namespace Hull

open scoped Classical

/-- Shearing the coordinate frame avoids vertical rays from the root. -/
private def horiz (c : ℝ) (z : ℂ) := z.re + c * z.im
private def run (c : ℝ) (a z : ℂ) := horiz c z - horiz c a
private def slope (c : ℝ) (a z : ℂ) := (z.im - a.im) / run c a z

private theorem choose_root (s : Finset ℂ) (hs : s.Nonempty) :
    ∃ (c : ℝ) (a : ℂ), a ∈ s ∧ ∀ x ∈ s.erase a, 0 < run c a x := by
  let bad := (s ×ˢ s).image (fun p => (p.1.re - p.2.re) / (p.2.im - p.1.im))
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset bad
  obtain ⟨a,ha,hmin⟩ := s.exists_min_image (horiz c) hs
  refine ⟨c,a,ha,?_⟩
  intro x hx
  obtain ⟨hne,hxs⟩ := Finset.mem_erase.mp hx
  apply sub_pos.mpr
  apply lt_of_le_of_ne (hmin x hxs)
  intro h
  unfold horiz at h
  by_cases he : x.im = a.im
  · rw [he] at h
    exact hne (Complex.ext (by linarith) he)
  · apply hc
    exact Finset.mem_image.mpr ⟨(a,x), Finset.mem_product.mpr ⟨ha,hxs⟩,
      (div_eq_iff (sub_ne_zero.mpr he)).mpr (by linarith)⟩

private theorem ray_segment {a b p : ℂ} {c d : ℝ}
    (hp : 0 < run c a p) (hb : 0 < run c a b)
    (hp' : p.im - a.im = d * run c a p)
    (hb' : b.im - a.im = d * run c a b)
    (hle : run c a p ≤ run c a b) :
    p ∈ segment ℝ a b := by
  let t := run c a p / run c a b
  have ht : 0 ≤ t := (div_pos hp hb).le
  have h1 : t ≤ 1 := (div_le_one hb).mpr hle
  have hu : t * run c a b = run c a p := div_mul_cancel₀ _ hb.ne'
  have hv : t * (b.im - a.im) = p.im - a.im := by
    rw [hb', hp', mul_left_comm, hu]
  refine ⟨1-t,t,sub_nonneg.mpr h1,ht,by ring,?_⟩
  unfold run horiz at hu
  apply Complex.ext
  · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
    linarith only [hu, congrArg (c * ·) hv]
  · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
    linarith only [hv]

/-- Along a sorted list of slopes the middle ray meets the opposite segment.
The opposite segment cannot come after its boundary vertex on that ray. -/
private theorem diagonal {a x b y : ℂ} {c : ℝ}
    (hx : 0 < run c a x) (hb : 0 < run c a b) (hy : 0 < run c a y)
    (hxb : slope c a x ≤ slope c a b) (hby : slope c a b ≤ slope c a y)
    (hbm : ∀ p ∈ segment ℝ x y, b ∉ segment ℝ a p) :
    ∃ p, p ∈ segment ℝ a b ∧ p ∈ segment ℝ x y := by
  let d := slope c a b
  let L (z : ℂ) := z.im - a.im - d * run c a z
  have hL : L x ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ hx).mp hxb)
  have hR : 0 ≤ L y := sub_nonneg.mpr ((le_div_iff₀ hy).mp hby)
  have hz : (0 : ℝ) ∈ segment ℝ (L x) (L y) := by
    rw [segment_eq_Icc (hL.trans hR)]
    exact ⟨hL,hR⟩
  obtain ⟨u,v,hu,hv,hs,hz⟩ := hz
  let p := u • x + v • y
  have hxy : p ∈ segment ℝ x y := ⟨u,v,hu,hv,hs,rfl⟩
  have huvp : run c a p = u * run c a x + v * run c a y := by
    simp only [p, run, horiz, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    linarith only [congrArg ((a.re + c * a.im) * ·) hs]
  have hp : 0 < run c a p := by
    rw [huvp]
    rcases hu.eq_or_lt with rfl | hu'
    · simp only [zero_add] at hs
      rw [hs, zero_mul, zero_add, one_mul]
      exact hy
    · exact add_pos_of_pos_of_nonneg (mul_pos hu' hx) (mul_nonneg hv hy.le)
  have hp' : p.im - a.im = d * run c a p := by
    rw [huvp]
    simp only [L, smul_eq_mul] at hz
    simp only [p, Complex.add_im, Complex.smul_im, smul_eq_mul]
    linarith only [hz, congrArg (a.im * ·) hs]
  have hb' : b.im - a.im = d * run c a b := (div_mul_cancel₀ _ hb.ne').symm
  rcases le_total (run c a p) (run c a b) with h|h
  · exact ⟨p, ray_segment hp hb hp' hb' h, hxy⟩
  · exact (hbm p hxy (ray_segment hb hp hb' hp' h)).elim

private def Irredundant (s : Finset ℂ) :=
  ∀ b ∈ s, b ∉ convexHull ℝ (↑(s.erase b) : Set ℂ)

private theorem prune (s : Finset ℂ) (hs : s.Nonempty) :
    ∃ t : Finset ℂ, t ⊆ s ∧ t.Nonempty ∧ (↑s : Set ℂ) ⊆ convexHull ℝ (↑t : Set ℂ) ∧
      Irredundant t := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : ∃ b ∈ s, b ∈ convexHull ℝ (↑(s.erase b) : Set ℂ)
    · obtain ⟨b,hb,hi⟩ := h
      have he : (s.erase b).Nonempty := by
        by_contra hn
        rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hi
        simp at hi
      obtain ⟨t,ht,hne,hsub,hir⟩ := ih _ (Finset.erase_ssubset hb) he
      refine ⟨t, ht.trans (Finset.erase_subset b s), hne, ?_, hir⟩
      intro z hz
      by_cases hz' : z = b
      · subst z
        exact convexHull_min hsub (convex_convexHull ℝ _) hi
      · exact hsub (Finset.mem_erase.mpr ⟨hz',hz⟩)
    · exact ⟨s,Finset.Subset.refl _,hs,subset_convexHull ℝ _,fun b hb hi => h ⟨b,hb,hi⟩⟩

private theorem sorted_fan {s : Finset ℂ} {c : ℝ} {a : ℂ}
    (ha : a ∈ s) (hu : ∀ x ∈ s.erase a, 0 < run c a x)
    (hmin : Irredundant s) (l : List ℂ) (hnodup : l.Nodup)
    (hsub : ∀ z ∈ l, z ∈ s.erase a)
    (hsorted : l.Pairwise (fun x y => slope c a x ≤ slope c a y)) :
    CrossingFan a l := by
  induction l with
  | nil => exact .point
  | cons x l ih =>
    cases l with
    | nil => exact .edge _
    | cons b ys =>
      obtain ⟨hxn,hn⟩ := List.nodup_cons.mp hnodup
      obtain ⟨hxs,hs⟩ := List.pairwise_cons.mp hsorted
      refine .insert (ih hn (fun z hz => hsub z (List.mem_cons_of_mem x hz)) hs) ?_
      intro y hy
      have hxt := hsub x List.mem_cons_self
      have hbt := hsub b (by simp)
      have hyt := hsub y (by simp [hy])
      apply diagonal (hu x hxt) (hu b hbt) (hu y hyt)
        (hxs b List.mem_cons_self) ((List.pairwise_cons.mp hs).1 y hy)
      intro p hp hbp
      obtain ⟨hba,hb⟩ := Finset.mem_erase.mp hbt
      have hxb : x ≠ b := fun h => hxn (by simp [h])
      have hyb : y ≠ b := fun h => (List.nodup_cons.mp hn).1 (h ▸ hy)
      let S : Set ℂ := ↑(s.erase b)
      have hm (z : ℂ) (hz : z ≠ b) (ht : z ∈ s) : z ∈ convexHull ℝ S :=
        subset_convexHull ℝ S (Finset.mem_erase.mpr ⟨hz,ht⟩)
      have hcv := convex_convexHull ℝ S
      have hpm := hcv.segment_subset (hm x hxb (Finset.mem_erase.mp hxt).2)
        (hm y hyb (Finset.mem_erase.mp hyt).2) hp
      exact hmin b hb (hcv.segment_subset (hm a hba.symm ha) hpm hbp)

private theorem make_fan (s : Finset ℂ) (hs : s.Nonempty) (hmin : Irredundant s) :
    ∃ (a : ℂ) (l : List ℂ), CrossingFan a l ∧ (a :: l).Nodup ∧
      ∀ z, z ∈ a :: l ↔ z ∈ s := by
  obtain ⟨c,a,ha,hu⟩ := choose_root s hs
  let cmp := fun x y => decide (slope c a x ≤ slope c a y)
  let l := (s.erase a).toList.mergeSort cmp
  have hmem (z : ℂ) : z ∈ l ↔ z ∈ s.erase a := by simp [l]
  have hnodup : l.Nodup :=
    (List.mergeSort_perm _ _).symm.nodup (Finset.nodup_toList _)
  have trans : ∀ x y z, cmp x y = true → cmp y z = true → cmp x z = true := by
    intro x y z
    simp only [cmp, decide_eq_true_eq]
    exact le_trans
  have total : ∀ x y, (cmp x y || cmp y x) = true := by
    intro x y
    simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  have hsorted : l.Pairwise (fun x y => slope c a x ≤ slope c a y) := by
    simpa only [cmp, decide_eq_true_eq] using
      (List.pairwise_mergeSort trans total (s.erase a).toList)
  refine ⟨a, l, sorted_fan ha hu hmin l hnodup (fun z hz => (hmem z).mp hz) hsorted,
    List.nodup_cons.mpr ⟨by simp [hmem], hnodup⟩, ?_⟩
  intro z
  by_cases h : z = a
  · simp [h,ha]
  · simp [hmem, Finset.mem_erase, h]

end Hull

/-- A presentation with no repeated or redundant vertices. -/
structure Boundary (xs : List ℂ) (a : ℂ) (tail : List ℂ) : Prop extends Presents xs a tail where
  nodup : (a :: tail).Nodup
  extreme : ∀ x ∈ a :: tail, x ∉ convexHull ℝ {z | z ∈ a :: tail ∧ z ≠ x}

/-- Every nonempty finite sample has a boundary. Redundant points are pruned,
a generic shear picks a unique leftmost vertex, and the other vertices are
sorted by slope from that vertex. -/
theorem exists_boundary (xs : List ℂ) (hne : xs ≠ []) :
    ∃ (a : ℂ) (tail : List ℂ), Boundary xs a tail := by
  classical
  have h : xs.toFinset.Nonempty := by
    cases xs with
    | nil => contradiction
    | cons x ys => exact ⟨x,by simp⟩
  obtain ⟨s,hsub,hs,hcov,hmin⟩ := Hull.prune _ h
  obtain ⟨a,l,hfan,hnodup,hmem⟩ := Hull.make_fan s hs hmin
  refine ⟨a,l,⟨⟨hfan,?_,?_⟩,hnodup,?_⟩⟩
  · intro x hx
    exact List.mem_toFinset.mp (hsub ((hmem x).mp hx))
  · intro x hx
    exact convexHull_mono (fun {z} hz => (hmem z).mpr hz) (hcov (List.mem_toFinset.mpr hx))
  · intro x hx hi
    apply hmin x ((hmem x).mp hx)
    exact convexHull_mono (s := {z | z ∈ a :: l ∧ z ≠ x})
      (fun {z} hz => Finset.mem_erase.mpr ⟨hz.2, (hmem z).mp hz.1⟩) hi

theorem exists_presentation (xs : List ℂ) (hne : xs ≠ []) :
    ∃ (a : ℂ) (tail : List ℂ), Presents xs a tail := by
  obtain ⟨a,t,h⟩ := exists_boundary xs hne
  exact ⟨a,t,h.toPresents⟩

open Filter
open scoped Topology Classical

/-- Half the cost of the boundary polygon, using edge cost `D`. -/
def hullCost (D : ℂ → ℂ → ℝ) (xs : List ℂ) : ℝ :=
  if h : xs = [] then 0 else
    let hex := exists_boundary xs h
    halfCost D hex.choose hex.choose_spec.choose

/-- Half the Euclidean perimeter of the boundary polygon of a finite sample. -/
def hullHalfPerim := hullCost dist

/-- For a pair limit additive along line segments, every finite fee tends
to half of the sum of that same cost around its convex hull. -/
theorem tendsto_hull_cost {D : ℂ → ℂ → ℝ} {f : ℕ → List ℂ → ℝ} (hf : ∀ n, IsFee (f n))
    (hd : ∀ x y : ℂ, Tendsto (fun n => f n [x,y]) atTop (𝓝 (D x y)))
    (hD : ∀ a p b : ℂ, p ∈ segment ℝ a b → D a p + D p b = D a b)
    (xs : List ℂ) :
    Tendsto (fun n => f n xs) atTop (𝓝 (hullCost D xs)) := by
  unfold hullCost
  split
  · next e =>
    subst xs
    have empty {g : List ℂ → ℝ} (hg : IsFee g) : g [] = 0 := by
      induction hg with
      | atom q => simp [cut]
      | zero => rfl
      | add _ _ h k => simp [h,k]
      | scale _ _ _ h => simp [h]
      | lim _ ht h =>
        exact tendsto_nhds_unique (ht []) (by simp_rw [h]; exact tendsto_const_nhds)
    simp_rw [fun n => empty (hf n)]
    exact tendsto_const_nhds
  · next h =>
    exact tendsto_hull_of_additive hf hd hD (exists_boundary xs h).choose_spec.choose_spec.toPresents

/-- Pairwise convergence of cut fees on the plane determines every finite fee. -/
theorem tendsto_hull_all {f : ℕ → List ℂ → ℝ} (hf : ∀ n, IsFee (f n))
    (hd : ∀ x y : ℂ, Tendsto (fun n => f n [x,y]) atTop (𝓝 (dist x y)))
    (xs : List ℂ) :
    Tendsto (fun n => f n xs) atTop (𝓝 (hullHalfPerim xs)) :=
  tendsto_hull_cost hf hd (fun _ _ _ hp => dist_add_dist_of_mem_segment hp) xs

/-- With a segment-additive pair limit, every admissible presentation
computes the same boundary cost. -/
theorem Presents.halfCost_eq {xs : List ℂ} {a : ℂ} {tail : List ℂ}
    (h : Presents xs a tail)
    {D : ℂ → ℂ → ℝ} {f : ℕ → List ℂ → ℝ} (hf : ∀ n, IsFee (f n))
    (hd : ∀ x y : ℂ, Tendsto (fun n => f n [x,y]) atTop (𝓝 (D x y)))
    (hD : ∀ a p b : ℂ, p ∈ segment ℝ a b → D a p + D p b = D a b) :
    halfCost D a tail = hullCost D xs :=
  tendsto_nhds_unique (tendsto_hull_of_additive hf hd hD h) (tendsto_hull_cost hf hd hD xs)

/-- In the setting of the limit theorem the chosen value agrees with the
length computed from any admissible boundary presentation. -/
theorem Presents.halfPerim_eq {xs : List ℂ} {a : ℂ} {tail : List ℂ}
    (h : Presents xs a tail)
    {f : ℕ → List ℂ → ℝ} (hf : ∀ n, IsFee (f n))
    (hd : ∀ x y : ℂ, Tendsto (fun n => f n [x,y]) atTop (𝓝 (dist x y))) :
    halfPerim a tail = hullHalfPerim xs :=
  tendsto_nhds_unique (tendsto_hull hf hd h) (tendsto_hull_all hf hd xs)

end Fourth
