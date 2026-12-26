import Balance
import Realize

/-!
# 同一有名边界的两个内部实现

只要一份边界词有两个不同实现，固定该词的重复位置与三个异色点，
再依次放开色名和重复位置，就至少有 2 × 24 × 5 份状态。
这是下界，未断言 240 整除总数。
-/

namespace Xinghan.Fixed

open Xinghan.Reduction
open Xinghan.Shadow (Seat)
open Xinghan.Shadow.Seat
open Xinghan.OrbitCount (fiber mem_fiber)
open Xinghan.Names (block mem_block)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}

theorem lower_count_of_pair (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) {all : List (State G v l)}
    (nd : all.Nodup) (total : ∀ z, z ∈ all)
    (z d : State G v l) (eq : d.val ∘ x = z.val ∘ x) (ne : d ≠ z) :
    240 ≤ all.length := by
  let u := pos x (root w z)
  have wheel : Wheel G v u := w.view _
  let L := fiber (phase wheel) all 0
  let read := fun i : State G v l => i.val
  have no : ¬ Boundary.Colorable G.edge := fun ok => bad ((double_iff w.rim rfl).mpr ok)
  have same : z.val (u p) = z.val (u r) := root_spec w z
  have dist := four_positions no wheel.rim z.property.1 same
  have sub (i : State G v l) (hi : i ∈ L) :=
    four_positions no wheel.rim i.property.1 ((root_iff wheel bad i).mp (mem_fiber.mp hi).2)
  have stable : ∀ i ∈ L, ∀ a b, ∃ j ∈ L, read j = Names.change l a b (read i) := by
    intro i hi a b
    refine ⟨relabel hs i a b,mem_fiber.mpr ⟨total _,(root_iff wheel bad _).mpr ?_⟩,rfl⟩
    change Names.change l a b i.val (u p) = Names.change l a b i.val (u r)
    rw [Names.change_at (in_table wheel hs p), Names.change_at (in_table wheel hs r),
      (root_iff wheel bad i).mp (mem_fiber.mp hi).2]
  let fixed := block read
    (block read (block read L (u p) (z.val (u p))) (u q) (z.val (u q))) (u s) (z.val (u s))
  have count : L.length = 24 * fixed.length :=
    Names.names_count read (nd.filter _) (fun _ _ h => Subtype.ext h)
      (in_table wheel hs p) (in_table wheel hs q) (in_table wheel hs s)
      (fun i hi => ⟨(sub i hi).pq,(sub i hi).pr,(sub i hi).qr⟩)
      stable _ _ _ dist.pq dist.pr dist.qr
  have member (i : State G v l) (h : i.val ∘ x = z.val ∘ x) : i ∈ fixed := by
    have matchAt (j : Seat) : i.val (u j) = z.val (u j) := congrFun h _
    have same' := (matchAt p).trans (same.trans (matchAt r).symm)
    have mi : i ∈ L := mem_fiber.mpr ⟨total i,(root_iff wheel bad i).mpr same'⟩
    exact mem_block.mpr ⟨mem_block.mpr ⟨mem_block.mpr ⟨mi,matchAt p⟩,matchAt q⟩,matchAt s⟩
  have subset : [d,z] ⊆ fixed := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|last
    · exact member _ eq
    · exact List.eq_of_mem_singleton last ▸ member z rfl
  have two : 2 ≤ fixed.length :=
    (show [d,z].Nodup by simp [ne]).length_le_of_subset subset
  have five : all.length = 5 * L.length := count_diagonals wheel hs bad nd total
  omega

theorem lower_count (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) {all : List (State G v l)}
    (nd : all.Nodup) (total : ∀ z, z ∈ all) (z : State G v l)
    (two : ∀ y : State G v l, ∃ d : State G v l, d.val ∘ x = y.val ∘ x ∧ d ≠ y) :
    240 ≤ all.length := by
  obtain ⟨d,eq,ne⟩ := two z
  exact lower_count_of_pair w hs bad nd total z d eq ne

end Xinghan.Fixed
