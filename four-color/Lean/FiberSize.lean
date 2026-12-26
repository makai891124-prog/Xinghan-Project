import BitFiber

/-! 每个读数的全部实现，按实际能出现的第一位分组，给出无重复的计数。 -/

namespace Xinghan.BitFiber

open Xinghan.Boundary (Color Proper)
open Xinghan.Kempe (Walk Two)
open Classical

variable {V : Type} {E : V → V → Prop} {pin : V → Prop}
  {c d : V → Color} {u v : V}

variable {l : List V}

noncomputable def ids (support : ∀ i, ¬ pin i → i ∈ l) (E : V → V → Prop) (c : V → Color) :=
  choose (key_table support E c)

theorem ids_nd (support : ∀ i, ¬ pin i → i ∈ l) (E : V → V → Prop) (c : V → Color) :
    (ids support E c).Nodup := (choose_spec (key_table support E c)).1

theorem ids_all (support : ∀ i, ¬ pin i → i ∈ l) (E : V → V → Prop) (c : V → Color) :
    ∀ i, i ∈ ids support E c := (choose_spec (key_table support E c)).2

noncomputable def block (support : ∀ i, ¬ pin i → i ∈ l) (E : V → V → Prop) (c : V → Color) :=
  (Fixed.switchCube (ids support E c)).map (realize E pin c)

theorem block_nd (support : ∀ i, ¬ pin i → i ∈ l) (E : V → V → Prop) (c : V → Color) :
    (block support E c).Nodup :=
  List.pairwise_map.mpr ((Fixed.cube_nodup (ids_nd support E c)).imp
    (fun ne h => ne (encoding_inj E pin c h)))

theorem mem_block (support : ∀ i, ¬ pin i → i ∈ l) (hc : Proper E c) :
    d ∈ block support E c ↔ Cell E pin c d := by
  constructor
  · intro h
    obtain ⟨σ,_,rfl⟩ := List.mem_map.mp h
    exact valid hc σ
  · intro h
    exact List.mem_map.mpr ⟨_,Fixed.cube_total (ids_all support E c) _,recover hc h⟩

theorem block_length (support : ∀ i, ¬ pin i → i ∈ l) (E : V → V → Prop) (c : V → Color) :
    (block support E c).length = 2 ^ (ids support E c).length := by simp [block,Fixed.cube_length]

variable {b : V → Color} {rs : List (V → Color)}

def Full (E : V → V → Prop) (pin : V → Prop) (b : V → Color) (ds : List (V → Color)) :=
  ∀ d, d ∈ ds ↔ Proper E d ∧ Same pin b d

theorem finite_full (support : ∀ i, ¬ pin i → i ∈ l) (E : V → V → Prop) (b : V → Color) :
    ∃ ds, Full E pin b ds := by
  obtain ⟨table,_,all⟩ := OrbitCount.finite_supported l b (fun d => Proper E d ∧ Same pin b d)
  refine ⟨table.map Subtype.val,fun d => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp h
    exact w.property.1
  · intro h
    have off : ∀ i, i ∉ l → d i = b i :=
      fun i o => h.2 i (byContradiction fun no => o (support i no))
    exact List.mem_map.mpr ⟨⟨d,h,off⟩,all _,rfl⟩

structure Reps (E : V → V → Prop) (pin : V → Prop) (b : V → Color)
    (rs : List (V → Color)) : Prop where
  good : ∀ c ∈ rs, Proper E c ∧ Same pin b c
  nd : (rs.map mask).Nodup
  cover : ∀ d, Proper E d → Same pin b d → ∃ c ∈ rs, mask c = mask d

theorem pick_masks (L : List (V → Color)) :
    ∃ rs : List (V → Color), rs ⊆ L ∧ (rs.map mask).Nodup ∧ ∀ d ∈ L, mask d ∈ rs.map mask := by
  induction L with
  | nil => exact ⟨[],by simp⟩
  | cons a L ih =>
    obtain ⟨rs,sub,nd,cov⟩ := ih
    by_cases old : mask a ∈ rs.map mask
    · refine ⟨rs,fun _ h => List.mem_cons_of_mem _ (sub h),nd,?_⟩
      intro d m
      rcases List.mem_cons.mp m with rfl|h
      · exact old
      · exact cov d h
    · refine ⟨a::rs,List.cons_subset_cons a sub,by simp [old,nd],?_⟩
      intro d m
      rcases List.mem_cons.mp m with rfl|h
      · simp
      · exact List.mem_cons_of_mem _ (cov d h)

theorem representatives (support : ∀ i, ¬ pin i → i ∈ l) (E : V → V → Prop) (b : V → Color) :
    ∃ rs, Reps E pin b rs := by
  obtain ⟨ds,full⟩ := finite_full support E b
  obtain ⟨rs,sub,nd,cov⟩ := pick_masks ds
  exact ⟨rs,fun c h => (full c).mp (sub h),nd,
    fun d hd sd => List.mem_map.mp (cov d ((full d).mpr ⟨hd,sd⟩))⟩

theorem split_all (rep : Reps E pin b rs) :
    (Proper E d ∧ Same pin b d) ↔ ∃ c ∈ rs, Cell E pin c d := by
  constructor
  · rintro ⟨hd,sd⟩
    obtain ⟨c,m,eq⟩ := rep.cover _ hd sd
    exact ⟨c,m,hd,fun i h => (sd i h).trans ((rep.good c m).2 i h).symm,eq.symm⟩
  · rintro ⟨c,m,hd,sd,_⟩
    exact ⟨hd,fun i h => (sd i h).trans ((rep.good c m).2 i h)⟩


theorem family_nd (support : ∀ i, ¬ pin i → i ∈ l)
    (good : ∀ c ∈ rs, Proper E c) (nd : (rs.map mask).Nodup) :
    (rs.flatMap (block support E)).Nodup := by
  induction rs with
  | nil => simp
  | cons c rs ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    have h := good c (by simp)
    have tail : ∀ d ∈ rs, Proper E d := fun d m => good d (List.mem_cons_of_mem _ m)
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨block_nd _ _ _,ih tail nd.2,?_⟩
    intro d left d' right eq
    subst d'
    obtain ⟨c',m,k⟩ := List.mem_flatMap.mp right
    exact nd.1 (List.mem_map.mpr ⟨c',m,((mem_block support (tail _ m)).mp k).2.2.symm.trans
      ((mem_block support h).mp left).2.2⟩)

theorem decompose (support : ∀ i, ¬ pin i → i ∈ l) (rep : Reps E pin b rs) :
    let ds := rs.flatMap (block support E)
    Full E pin b ds ∧ ds.Nodup ∧
      ds.length = (rs.map fun c => 2 ^ (ids support E c).length).sum := by
  refine ⟨?_,family_nd support (fun c m => (rep.good c m).1) rep.nd,?_⟩
  · intro d
    rw [List.mem_flatMap,split_all rep]
    exact exists_congr fun c => and_congr_right fun m => mem_block support (rep.good c m).1
  · clear rep
    induction rs with
    | nil => rfl
    | cons c rs ih => simp [block_length,ih]


end Xinghan.BitFiber
