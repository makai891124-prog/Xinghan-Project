import Reroute

/-!
# 圈外独立换位与阻挡路的容斥

先固定同一个删点图、同一份旧着色、同一张边界读数表。用若干互不相交的
闭合双色区域作为开关。开关之间允许独立选择，路径事件之间不假设独立。
表按位置计数，不假定不同的选择一定给出不同的着色。
-/
namespace Xinghan.Fixed

open Xinghan.Reduction (Graph cut Supports DoubleUse)
open Xinghan.Kempe (Color Two Walk Link Closed paint flip)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink

variable {V I : Type} {G : Graph V} {v : V} {x : Seat → V}
  {c : V → Color} {a b : Color} {W : I → V → Prop}
  {o : Seat} {f : Ink → Color} {l : List V}

/-- 每组开关只用一个固定色对 a、b。两色可以任意指定。 -/
structure SwitchFamily (G : Graph V) (v : V) (x : Seat → V)
    (c : V → Color) (a b : Color) (W : I → V → Prop) : Prop where
  closed : ∀ i, Closed (cut G v).edge c a b (W i)
  separate : ∀ i j u, W i u → W j u → i = j
  outside : ∀ i j, ¬ W i (x j)

def chosen (W : I → V → Prop) (σ : I → Bool) (u : V) : Prop :=
  ∃ i, W i u ∧ σ i = true

noncomputable def switched (c : V → Color) (a b : Color) (W : I → V → Prop)
    (σ : I → Bool) : V → Color := paint c a b (chosen W σ)

theorem SwitchFamily.union_closed (h : SwitchFamily G v x c a b W) (σ : I → Bool) :
    Closed (cut G v).edge c a b (chosen W σ) where
  inside := by
    rintro u ⟨i,hu,_⟩
    exact (h.closed i).inside hu
  next := by
    rintro u y ⟨i,hu,on⟩ e hy
    exact ⟨i,(h.closed i).next hu e hy,on⟩

theorem SwitchFamily.legal (h : SwitchFamily G v x c a b W)
    (hc : Good G v c) (σ : I → Bool) : Good G v (switched c a b W σ) := by
  have old : Kempe.Proper (cut G v).edge c := fun {_ _} e => hc _ _ e
  exact fun _ _ e => Kempe.swap_proper old (h.union_closed σ) e

theorem SwitchFamily.rim (h : SwitchFamily G v x c a b W) (σ : I → Bool) :
    switched c a b W σ ∘ x = c ∘ x := by
  funext j
  have away : ¬ chosen W σ (x j) := by
    rintro ⟨i,hi,_⟩
    exact h.outside i j hi
  exact Kempe.paint_out away

theorem SwitchFamily.chart (h : SwitchFamily G v x c a b W)
    (chart : Chart (c ∘ x) o f) (σ : I → Bool) :
    Chart (switched c a b W σ ∘ x) o f := by
  rw [h.rim]
  exact chart

def updateBit (c : V → Color) (a b : Color) (bit : Bool) (u : V) : Color :=
  if bit then flip a b (c u) else c u

/-- 身处 W i 的点，其新颜色只依赖第 i 位。 -/
theorem SwitchFamily.local_bit (h : SwitchFamily G v x c a b W) (σ : I → Bool)
    {i : I} {u : V} (hu : W i u) :
    switched c a b W σ u = updateBit c a b (σ i) u := by
  unfold switched updateBit
  split
  next on => exact Kempe.paint_in (show chosen W σ u from ⟨i,hu,on⟩)
  next off =>
    apply Kempe.paint_out
    rintro ⟨j,hj,on⟩
    exact off ((h.separate i j u hu hj).symm ▸ on)

theorem untouched_bit (c : V → Color) (a b : Color) (σ : I → Bool)
    {u : V} (hu : ∀ i, ¬ W i u) : switched c a b W σ u = c u := by
  unfold switched
  apply Kempe.paint_out
  rintro ⟨i,hi,_⟩
  exact hu i hi

/-- 区域 r 生效，须在其中有一条 q 到 s 的走法，且 r 内每个点都能用作 BC 点。
    r 可以比一条具体路径大。 -/
def routeEvent (G : Graph V) (v : V) (x : Seat → V) (o : Seat) (f : Ink → Color)
    (D : (I → Bool) → V → Color) (r : V → Prop) (σ : I → Bool) : Prop :=
  Walk (cut G v).edge r (pos x o q) (pos x o s) ∧
  ∀ u, r u → Two (D σ) (f B) (f C) u

def hasRoute (G : Graph V) (v : V) (x : Seat → V) (o : Seat) (f : Ink → Color)
    (D : (I → Bool) → V → Color) (σ : I → Bool) : Prop :=
  Link (cut G v).edge (D σ) (f B) (f C) (pos x o q) (pos x o s)

def RouteCover (G : Graph V) (v : V) (x : Seat → V) (o : Seat) (f : Ink → Color)
    (D : (I → Bool) → V → Color) (choices : List (I → Bool))
    (routes : List (V → Prop)) : Prop :=
  ∀ σ ∈ choices, hasRoute G v x o f D σ → Sieve.hit routes (routeEvent G v x o f D) σ

variable {D : (I → Bool) → V → Color} {choices : List (I → Bool)}
  {routes : List (V → Prop)}

theorem hit_is_route {σ : I → Bool} (hit : Sieve.hit routes (routeEvent G v x o f D) σ) :
    hasRoute G v x o f D σ := by
  obtain ⟨_,_,walk,valid⟩ := hit
  exact stay_inside walk (fun u path => valid u path.ends)

/-- 任意覆盖表的完整容斥值，恰为仍能阻挡的选择数。 -/
theorem route_count (cover : RouteCover G v x o f D choices routes) :
    Sieve.full choices routes (routeEvent G v x o f D) =
      (Sieve.count choices (hasRoute G v x o f D) : Int) := by
  rw [← Sieve.inclusion_exclusion]
  exact congrArg (fun n : Nat => (n : Int))
    (Sieve.count_congr (fun σ mem => ⟨hit_is_route,cover σ mem⟩))

/-- 对已给的有限选择表，总能取每次选择产生的整个 BC 点集作为候选区域。 -/
theorem cover_by_choices (G : Graph V) (v : V) (x : Seat → V) (o : Seat)
    (f : Ink → Color) (D : (I → Bool) → V → Color) (choices : List (I → Bool)) :
    RouteCover G v x o f D choices (choices.map fun σ => Two (D σ) (f B) (f C)) := by
  intro σ mem path
  exact ⟨_,List.mem_map.mpr ⟨σ,mem,rfl⟩,path,fun _ h => h⟩

/-- 只依赖顶点表，逐个决定纳入或排除。这是覆盖表存在性的直接构造，
    不是为实际计算推荐的短表。 -/
def subRegions : List V → List (V → Prop)
  | [] => [fun _ => False]
  | u :: tail =>
    let S := subRegions tail
    S ++ S.map (fun r z => z = u ∨ r z)

theorem subRegions_mem {R : V → Prop} (supported : ∀ u, R u → u ∈ l) :
    R ∈ subRegions l := by
  induction l generalizing R with
  | nil =>
    have eq : R = (fun _ => False) := by
      funext u
      exact propext ⟨fun h => List.not_mem_nil (supported u h),False.elim⟩
    exact List.mem_singleton.mpr eq
  | cons u tail ih =>
    apply List.mem_append.mpr
    by_cases hu : R u
    · let T := fun z => R z ∧ z ≠ u
      have inside (z) (h : T z) : z ∈ tail :=
        (List.mem_cons.mp (supported z h.1)).resolve_left h.2
      refine .inr (List.mem_map.mpr ⟨T,ih inside,?_⟩)
      funext z
      apply propext
      constructor
      · rintro (rfl | h)
        · exact hu
        · exact h.1
      · intro h
        by_cases eq : z = u
        · exact .inl eq
        · exact .inr ⟨h,eq⟩
    · refine .inl (ih ?_)
      intro z h
      exact (List.mem_cons.mp (supported z h)).resolve_left (fun he => hu (he ▸ h))

/-- 这个有限表对所有选择同时成立。即使染色函数在支撑表外有任意取值，
    从 q 出发沿图边可达的点仍都在支撑表内。 -/
theorem cover_by_support (w : Wheel G v x) (hs : Supports (cut G v) l)
    (o : Seat) (f : Ink → Color) (D : (I → Bool) → V → Color)
    (choices : List (I → Bool)) : RouteCover G v x o f D choices (subRegions l) := by
  intro σ _ path
  let r := fun u => u ∈ l ∧ Two (D σ) (f B) (f C) u
  refine ⟨r,subRegions_mem (fun _ h => h.1),?_,fun _ h => h.2⟩
  refine stay_inside path ?_
  intro u walk
  refine ⟨?_,walk.ends⟩
  cases walk with
  | start => exact in_table w hs _
  | step _ edge _ => exact edge.elim (fun e => (hs.2 _ _ e).2) (fun e => (hs.2 _ _ e).1)

/-! 一个区域对选择的约束分为与选择无关的部分，以及每一位允许的取值。 -/

def staticRegion (G : Graph V) (v : V) (x : Seat → V) (o : Seat) (f : Ink → Color)
    (c : V → Color) (W : I → V → Prop) (r : V → Prop) : Prop :=
  Walk (cut G v).edge r (pos x o q) (pos x o s) ∧
  ∀ u, r u → (∀ i, ¬ W i u) → Two c (f B) (f C) u

def bitAllowed (c : V → Color) (a b : Color) (W : I → V → Prop) (f : Ink → Color)
    (r : V → Prop) (i : I) (bit : Bool) : Prop :=
  ∀ u, r u → W i u → Two (updateBit c a b bit) (f B) (f C) u

theorem region_iff_bits (h : SwitchFamily G v x c a b W)
    (o : Seat) (f : Ink → Color) (r : V → Prop) (σ : I → Bool) :
    routeEvent G v x o f (switched c a b W) r σ ↔
      staticRegion G v x o f c W r ∧ ∀ i, bitAllowed c a b W f r i (σ i) := by
  constructor
  · rintro ⟨walk,ok⟩
    refine ⟨⟨walk,?_⟩,?_⟩
    · intro u hu off
      have known := ok u hu
      rwa [Two,untouched_bit c a b σ off] at known
    · intro i u hu on
      have known := ok u hu
      rwa [Two,h.local_bit σ on] at known
  · rintro ⟨⟨walk,base⟩,bits⟩
    refine ⟨walk,?_⟩
    intro u hu
    unfold Two
    by_cases on : ∃ i, W i u
    · obtain ⟨i,hi⟩ := on
      rw [h.local_bit σ hi]
      exact bits i u hu hi
    · have off : ∀ i, ¬ W i u := fun i e => on ⟨i,e⟩
      rw [untouched_bit c a b σ off]
      exact base u hu off

/-- 任意多区域的交事件仍只需逐位相交。允许某一位的两个取值都被排除。 -/
theorem meet_iff_bits (h : SwitchFamily G v x c a b W)
    (o : Seat) (f : Ink → Color) (routes : List (V → Prop)) (σ : I → Bool) :
    Sieve.meet routes (routeEvent G v x o f (switched c a b W)) σ ↔
      (∀ r ∈ routes, staticRegion G v x o f c W r) ∧
      ∀ i, ∀ r ∈ routes, bitAllowed c a b W f r i (σ i) := by
  constructor
  · intro all
    have both := fun r hr => (region_iff_bits h o f r σ).mp (all r hr)
    exact ⟨fun r hr => (both r hr).1,fun i r hr => (both r hr).2 i⟩
  · rintro ⟨base,bits⟩ r hr
    exact (region_iff_bits h o f r σ).mpr ⟨base r hr,fun i => bits i r hr⟩

theorem meet_count_bits (h : SwitchFamily G v x c a b W)
    (o : Seat) (f : Ink → Color) (routes : List (V → Prop)) (choices : List (I → Bool)) :
    Sieve.count choices (Sieve.meet routes (routeEvent G v x o f (switched c a b W))) =
      Sieve.count choices (fun σ =>
        (∀ r ∈ routes, staticRegion G v x o f c W r) ∧
        ∀ i, ∀ r ∈ routes, bitAllowed c a b W f r i (σ i)) :=
  Sieve.count_congr (fun σ _ => meet_iff_bits h o f routes σ)

/-- 小于清单长度便有空缺；数的对象是选择，不是路径的条数。 -/
theorem switch_sieve (w : Wheel G v x) (z : State G v l)
    (chart : Chart (z.val ∘ x) o f) (family : SwitchFamily G v x z.val a b W)
    (cover : RouteCover G v x o f (switched z.val a b W) choices routes)
    (lt : Sieve.full choices routes (routeEvent G v x o f (switched z.val a b W)) <
      (choices.length : Int)) : DoubleUse G v := by
  apply Classical.byContradiction
  intro bad
  have all : ∀ σ ∈ choices, hasRoute G v x o f (switched z.val a b W) σ := by
    intro σ _
    exact Interior.route w (family.chart chart σ)
      (Cuts.six_of_all (linked_of_bad w bad) (family.legal z.property.1 σ))
  rw [route_count cover,Sieve.count_all all] at lt
  exact (Int.lt_irrefl _) lt

/-! ## 完整选择表的交事件计数

当每个开关恰好出现一次，按各位可取值数相乘。证明对任意长度归纳；
使用乘积公式时，不需要把选择表展开。
-/

open Classical

noncomputable def raiseBit (i : I) (σ : I → Bool) (j : I) : Bool :=
  if j = i then true else σ j

noncomputable def switchCube : List I → List (I → Bool)
  | [] => [fun _ => false]
  | i :: rest =>
    let xs := switchCube rest
    xs ++ xs.map (raiseBit i)

theorem cube_length (ids : List I) : (switchCube ids).length = 2 ^ ids.length := by
  induction ids with
  | nil => rfl
  | cons i ids ih => simp [switchCube,ih,Nat.pow_succ,Nat.mul_two]

theorem cube_off {ids : List I} {σ : I → Bool} {i : I}
    (mem : σ ∈ switchCube ids) (off : i ∉ ids) : σ i = false := by
  induction ids generalizing σ with
  | nil =>
    rw [List.eq_of_mem_singleton mem]
  | cons j ids ih =>
    have neq : i ≠ j := fun eq => off (List.mem_cons.mpr (.inl eq))
    have miss : i ∉ ids := fun h => off (List.mem_cons_of_mem _ h)
    rcases List.mem_append.mp mem with old|new
    · exact ih old miss
    obtain ⟨τ,m,rfl⟩ := List.mem_map.mp new
    simpa [raiseBit,neq] using ih m miss

theorem cube_matches (ids : List I) (σ : I → Bool) :
    ∃ τ ∈ switchCube ids, ∀ i ∈ ids, τ i = σ i := by
  induction ids with
  | nil => exact ⟨_,List.mem_singleton_self _,by simp⟩
  | cons i ids ih =>
    by_cases dup : i ∈ ids
    · obtain ⟨τ,m,h⟩ := ih
      exact ⟨τ,List.mem_append.mpr (.inl m),fun j hj =>
        h j ((List.mem_cons.mp hj).elim (fun e => e.symm ▸ dup) id)⟩
    obtain ⟨τ,m,h⟩ := ih
    cases val : σ i with
    | false =>
      refine ⟨τ,List.mem_append.mpr (.inl m),?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|t
      · exact (cube_off m dup).trans val.symm
      · exact h j t
    | true =>
      refine ⟨raiseBit i τ,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨τ,m,rfl⟩)),?_⟩
      intro j hj
      by_cases ji : j = i
      · simp [raiseBit,ji,val]
      · exact (ite_eq_right ji).trans (h _ ((List.mem_cons.mp hj).resolve_left ji))

theorem cube_total {ids : List I} (all : ∀ i, i ∈ ids) (σ : I → Bool) :
    σ ∈ switchCube ids := by
  obtain ⟨τ,m,h⟩ := cube_matches ids σ
  exact (show τ = σ from funext (fun i => h i (all i))) ▸ m

theorem cube_nodup {ids : List I} (nd : ids.Nodup) : (switchCube ids).Nodup := by
  induction ids with
  | nil => simp [switchCube]
  | cons i ids ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    refine List.nodup_append.mpr ⟨ih unique,?_,?_⟩
    · apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem ?_ (ih unique)
      intro σ τ m n neq eq
      apply neq
      funext j
      by_cases ji : j = i
      · subst j
        exact (cube_off m fresh).trans (cube_off n fresh).symm
      · simpa [raiseBit,ji] using congrFun eq j
    · intro σ m τ n eq
      obtain ⟨ρ,_,rfl⟩ := List.mem_map.mp n
      have away := cube_off m fresh
      rw [eq] at away
      simp [raiseBit] at away

theorem cube_count_map {X Y : Type} (g : X → Y) (L : List X) (P : Y → Prop) :
    Sieve.count (L.map g) P = Sieve.count L (fun x => P (g x)) := by
  unfold Sieve.count Sieve.restrictTo
  rw [List.filter_map,List.length_map]
  rfl

theorem cube_guard {X : Type} (L : List X) (P : X → Prop) (ok : Prop) :
    Sieve.count L (fun x => ok ∧ P x) = if ok then Sieve.count L P else 0 := by
  by_cases h : ok
  · simp [h]
  · rw [ite_eq_right h]
    exact Sieve.count_none (fun _ _ p => h p.1)

theorem cube_product (ids : List I) (nd : ids.Nodup) (ok : I → Bool → Prop) :
    Sieve.count (switchCube ids) (fun σ => ∀ i ∈ ids, ok i (σ i)) =
      (ids.map fun i => Sieve.count [false,true] (ok i)).prod := by
  induction ids with
  | nil =>
    rw [Sieve.count_all (by simp)]
    rfl
  | cons i ids ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    let P := fun σ : I → Bool => ∀ j ∈ ids, ok j (σ j)
    have off : ∀ σ ∈ switchCube ids,
        (∀ j ∈ i :: ids, ok j (σ j)) ↔ ok i false ∧ P σ := by
      intro σ m
      simp [P,cube_off m fresh]
    have on : ∀ σ ∈ switchCube ids,
        (∀ j ∈ i :: ids, ok j (raiseBit i σ j)) ↔ ok i true ∧ P σ := by
      intro σ _
      have eq (j) (mem : j ∈ ids) : raiseBit i σ j = σ j :=
        ite_eq_right (fun h : j = i => fresh (h ▸ mem))
      constructor
      · intro valid
        refine ⟨by simpa [raiseBit] using valid i List.mem_cons_self,?_⟩
        intro j mem
        rw [← eq j mem]
        exact valid _ (List.mem_cons_of_mem _ mem)
      · rintro ⟨hi,tail⟩ j mem
        rcases List.mem_cons.mp mem with rfl|hj
        · simpa [raiseBit] using hi
        · rw [eq _ hj]
          exact tail j hj
    have size : Sieve.count (switchCube ids) P = _ := ih unique
    rw [switchCube,Sieve.count_append,cube_count_map,
      Sieve.count_congr off,Sieve.count_congr on,cube_guard,cube_guard,size,
      List.map_cons,List.prod_cons]
    have one (b : Bool) : Sieve.count [b] (ok i) = if ok i b then 1 else 0 := by
      by_cases h : ok i b <;> simp [Sieve.count,Sieve.restrictTo,h]
    rw [show Sieve.count [false,true] (ok i) =
      Sieve.count [false] (ok i) + Sieve.count [true] (ok i) from
        Sieve.count_append [false] [true] (ok i),one,one,Nat.add_mul]
    have mulguard (R : Prop) (n : Nat) :
        (if R then 1 else 0) * n = if R then n else 0 := by split <;> simp
    rw [mulguard,mulguard]

/-- 与选择无关的区域条件先行筛除。剩余各位按允许值数相乘。 -/
noncomputable def switchProduct (G : Graph V) (v : V) (x : Seat → V)
    (o : Seat) (f : Ink → Color) (c : V → Color) (a b : Color) (W : I → V → Prop)
    (ids : List I) (routes : List (V → Prop)) : Nat :=
  if ∀ r ∈ routes, staticRegion G v x o f c W r then
    (ids.map fun i => Sieve.count [false,true]
      (fun bit => ∀ r ∈ routes, bitAllowed c a b W f r i bit)).prod
  else 0

theorem switch_product (h : SwitchFamily G v x c a b W) (o : Seat) (f : Ink → Color)
    (routes : List (V → Prop)) {ids : List I} (nd : ids.Nodup) (total : ∀ i, i ∈ ids) :
    Sieve.count (switchCube ids) (Sieve.meet routes (routeEvent G v x o f (switched c a b W))) =
      switchProduct G v x o f c a b W ids routes := by
  let ok := fun i bit => ∀ r ∈ routes, bitAllowed c a b W f r i bit
  have all : Sieve.count (switchCube ids) (fun σ => ∀ i, ok i (σ i)) =
      (ids.map fun i => Sieve.count [false,true] (ok i)).prod := by
    rw [← cube_product ids nd ok]
    exact Sieve.count_congr (fun σ _ => ⟨fun h i _ => h i,fun h i => h i (total i)⟩)
  rw [meet_count_bits h o f routes (switchCube ids),cube_guard,all]
  by_cases valid : ∀ r ∈ routes, staticRegion G v x o f c W r <;>
    simp [switchProduct,valid,ok]

/-- 不展开开关选择表的判据。公式仍含区域表上各非空子表的容斥项。 -/
theorem switch_sieve_product (w : Wheel G v x) (z : State G v l)
    (chart : Chart (z.val ∘ x) o f) (family : SwitchFamily G v x z.val a b W)
    {ids : List I} (nd : ids.Nodup) (total : ∀ i, i ∈ ids)
    (cover : RouteCover G v x o f (switched z.val a b W) (switchCube ids) routes)
    (lt : ((Sieve.selections routes).map (fun L => (-1 : Int) ^ (L.length + 1) *
      (switchProduct G v x o f z.val a b W ids L : Int))).sum < ((2 ^ ids.length : Nat) : Int)) :
    DoubleUse G v := by
  apply switch_sieve w z chart family cover
  have eq : Sieve.term (switchCube ids) (routeEvent G v x o f (switched z.val a b W)) =
      (fun L => (-1 : Int) ^ (L.length + 1) *
        (switchProduct G v x o f z.val a b W ids L : Int)) := by
    funext L
    rw [Sieve.term,switch_product family o f L nd total]
  rwa [Sieve.full,eq,cube_length]

end Xinghan.Fixed
