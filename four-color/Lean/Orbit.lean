import Fixed
import OrbitCount

/-!
# 删除中心后，用同一张图的所有完整着色作状态

支撑表应取删点图实际计数的顶点。表外一律固定为 00。
若把已删除的中心也放进表，会把一个无关的四倍因子带入计数。
-/

namespace Xinghan.Fixed

open Xinghan.Reduction
open Xinghan.Shadow (Seat Ink Chart atSeat next raw tau)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Link)
open Xinghan.OrbitCount (Finite fiber)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {o : Seat} {f : Ink → Color} {c : V → Color}

abbrev State (G : Graph V) (v : V) (l : List V) :=
  {c : V → Color // Good G v c ∧ ∀ i, i ∉ l → c i = (false,false)}

theorem finite_states (G : Graph V) (v : V) (l : List V) : Finite (State G v l) :=
  OrbitCount.finite_supported l (fun _ => (false,false)) (Good G v)

theorem in_table (w : Wheel G v x) (hs : Supports (cut G v) l) (i : Seat) : x i ∈ l :=
  (hs.2 _ _ (w.edge i)).1

theorem block_in_table (w : Wheel G v x) (hs : Supports (cut G v) l)
    {i : V} (hi : Block G v x o f c i) : i ∈ l := by
  unfold Block Kempe.Link at hi
  cases hi with
  | start => exact in_table w hs _
  | step _ e _ =>
    rcases e with e | e
    · exact (hs.2 _ _ e).2
    · exact (hs.2 _ _ e).1

noncomputable def onGraph (w : Wheel G v x) (hs : Supports (cut G v) l)
    (o : Seat) (f : Ink → Color) (z : State G v l) : State G v l :=
  ⟨move G v x o f z.val,move_good z.property.1 x o f,fun i hi =>
    (Kempe.paint_out (U := Block G v x o f z.val) (a := f A) (b := f C) (c := z.val)
      (fun e => hi (block_in_table w hs e))).trans (z.property.2 i hi)⟩

theorem onGraph_twice (w : Wheel G v x) (hs : Supports (cut G v) l)
    (o : Seat) (f : Ink → Color) (z : State G v l) :
    onGraph w hs o f (onGraph w hs o f z) = z :=
  Subtype.ext (move_twice G v x o f z.val)

/-- 选一个同色对。若双重复用失败，这个起点实际上唯一。 -/
noncomputable def root (w : Wheel G v x) (z : State G v l) : Seat :=
  Classical.choose (has_merge w z.property.1)

theorem root_spec (w : Wheel G v x) (z : State G v l) :
    Shadow.Merge (z.val ∘ x) (root w z) :=
  Classical.choose_spec (has_merge w z.property.1)

noncomputable def ink (w : Wheel G v x) (z : State G v l) : Ink → Color :=
  readInk z.val (pos x (root w z))

theorem actual (w : Wheel G v x) (bad : ¬ DoubleUse G v) (z : State G v l) :
    Chart (z.val ∘ x) (root w z) (ink w z) :=
  chart_at w bad z.property.1 (root_spec w z)

noncomputable def tick (w : Wheel G v x) (hs : Supports (cut G v) l)
    (z : State G v l) : State G v l := onGraph w hs (root w z) (ink w z) z

theorem tick_read (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) :
    root w (tick w hs z) = jump (root w z) ∧
    ink w (tick w hs z) = ink w z ∘ tau := by
  have h := actual w bad z
  have sep := fun b => bad (collision_wins w z.property.1 h b)
  have last : Chart ((tick w hs z).val ∘ x) (jump (root w z)) (ink w z ∘ tau) :=
    move_chart w h sep
  exact chart_unique (actual w bad _) last

/-- 自适应规则仍为单射。先读出旧起点和旧色名，才有权反向做同一个操作。 -/
theorem tick_inj (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (y z : State G v l) (eq : tick w hs y = tick w hs z) :
    y = z := by
  obtain ⟨oy,fy⟩ := tick_read w hs bad y
  obtain ⟨oz,fz⟩ := tick_read w hs bad z
  rw [eq] at oy fy
  have oe := jump_inj (oy.symm.trans oz)
  have fe : ink w y = ink w z := by
    funext j
    have a := congrFun (fy.symm.trans fz) (Shadow.rev j)
    simpa only [Function.comp_apply,Shadow.tau_rev] using a
  unfold tick at eq
  rw [oe,fe] at eq
  have e := congrArg (onGraph w hs (root w z) (ink w z)) eq
  simpa only [onGraph_twice] using e

def index : Seat → Nat
  | p => 0
  | s => 1
  | q => 2
  | t => 3
  | r => 4

theorem index_lt (i : Seat) : index i < 5 := by cases i <;> exact Nat.lt_succ_of_le (by simp [index])
theorem index_jump (i : Seat) : index (jump i) = (index i + 1) % 5 := by cases i <;> rfl
theorem index_zero {i : Seat} : index i = 0 ↔ i = p := by cases i <;> simp [index]

noncomputable def phase (w : Wheel G v x) (z : State G v l) := index (root w z)

theorem phase_advance (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) (z : State G v l) :
    phase w (tick w hs z) = (phase w z + 1) % 5 := by
  unfold phase
  rw [(tick_read w hs bad z).1,index_jump]

theorem equal_diagonals (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) {all : List (State G v l)} (nd : all.Nodup) (total : ∀ z, z ∈ all)
    (i : Nat) (hi : i < 5) :
    (fiber (phase w) all i).length = (fiber (phase w) all 0).length :=
  OrbitCount.cycle_equal (by omega : 0 < 5) nd total (tick w hs)
    (tick_inj w hs bad) (phase w) (fun _ => index_lt _) (phase_advance w hs bad) i hi

theorem count_diagonals (w : Wheel G v x) (hs : Supports (cut G v) l)
    (bad : ¬ DoubleUse G v) {all : List (State G v l)} (nd : all.Nodup) (total : ∀ z, z ∈ all) :
    all.length = 5 * (fiber (phase w) all 0).length :=
  OrbitCount.cycle_count (by omega : 0 < 5) nd total (tick w hs)
    (tick_inj w hs bad) (phase w) (fun _ => index_lt _) (phase_advance w hs bad)

end Xinghan.Fixed
