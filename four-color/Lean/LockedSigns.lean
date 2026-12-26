import LockedFiber
import SignCube
import BitFiber

/-!
# 同一条内部开关在两种观测下的 Walsh 系数

固定 ABACD。第一位相同的边把 x、y 连成一个自由分量，z 则连到 p。
在所有相容着色上，只问 BC、BD 是否都连通，看不到这一位。
再问指定的两次交换是否干扰，就能检出这一位。以下使用未归一化的整数和。
-/

namespace Xinghan.LockedFiber

open V
open Xinghan.Kempe (Color Link Clash)
open Xinghan.BitFiber (Cell Key tag Reach here)
open Xinghan.Fixed (switchCube raiseBit)
open Xinghan.SignCube (walsh indicator)

theorem first_cell : Cell E rim first first :=
  ⟨fun _ _ e => first_ok.1 e, fun _ _ => rfl, rfl⟩

theorem second_cell : Cell E rim first second := by
  refine ⟨fun _ _ e => second_ok.1 e, ?_, ?_⟩
  · exact show ∀ i ∈ [p,q,r,s,t], second i = first i from by decide
  · funext i
    cases i <;> rfl

/-- 在这张图上，固定第一位并未丢失任何与边界相容的着色。 -/
theorem cell_iff_fiber (c : V → Color) : Cell E rim first c ↔ Fiber c := by
  constructor
  · rintro ⟨hc,h,_⟩
    exact ⟨fun {_ _} e => hc _ _ e, h p (by decide), h q (by decide),
      h r (by decide), h s (by decide), h t (by decide)⟩
  · intro hc
    rcases (fixed_iff c).mp hc with rfl | rfl
    · exact first_cell
    · exact second_cell

/-- 两个实现的第二位在 x 处不同，故 x 必有自由分量标签。 -/
theorem mark_x : ∃ i, tag E rim first x = some i := by
  have diff := BitFiber.bit_at first_cell.1 second_cell x
  cases hx : tag E rim first x with
  | none =>
    rw [hx] at diff
    change false = true at diff
    contradiction
  | some i => exact ⟨i, rfl⟩

/-- 任一自由分量都必须是 x 所在的那个。 -/
theorem key_at_x (i : Key E rim first) : tag E rim first x = some i := by
  obtain ⟨u,away,mark⟩ := BitFiber.represented i
  cases u
  case x => exact mark
  case y =>
    have xy : Reach E first x y := (here _ _ _).step (.inl ⟨by decide,rfl⟩) trivial
    exact (BitFiber.tag_eq rim xy).trans mark
  case z =>
    have zp : Reach E first z p := (here _ _ _).step (.inl ⟨by decide,rfl⟩) trivial
    rw [BitFiber.tag_eq rim zp, BitFiber.tag_pin E first (by decide)] at mark
    contradiction
  all_goals exact (away (by decide)).elim

theorem one_free_component : ∃ i : Key E rim first, ∀ j : Key E rim first, j = i := by
  obtain ⟨i,h⟩ := mark_x
  exact ⟨i,fun j => Option.some.inj ((key_at_x j).symm.trans h)⟩

abbrev Setting := Unit → Bool

def off : Setting := fun _ => false
def on : Setting := fun _ => true
def chooseBit (u : Setting) : V → Color := if u () then second else first

theorem setting_cases (u : Setting) : u = off ∨ u = on := by
  cases h : u () with
  | false => exact .inl (funext fun i => by cases i; exact h)
  | true => exact .inr (funext fun i => by cases i; exact h)

/-- 这两份着色正是实际分量逐点翻转所产生的结果。 -/
theorem realize_unit (u : Setting) :
    BitFiber.realize E rim first (fun _ => u ()) = chooseBit u := by
  obtain ⟨i,hx⟩ := mark_x
  have hc := (cell_iff_fiber _).mp
    (BitFiber.valid (pin := rim) first_cell.1 (fun _ => u ()))
  rcases (fixed_iff _).mp hc with h | h
  · have read := congrFun h x
    unfold BitFiber.realize at read
    rw [hx] at read
    rcases setting_cases u with rfl | rfl
    · exact h
    · exact absurd read (show D ≠ C from by decide)
  · have read := congrFun h x
    unfold BitFiber.realize at read
    rw [hx] at read
    rcases setting_cases u with rfl | rfl
    · exact absurd read (show C ≠ D from by decide)
    · exact h

theorem cube_one : switchCube [()] = [off,on] := by
  have raised : raiseBit () off = on := by
    funext i
    cases i
    simp [raiseBit,on]
  change [off] ++ [raiseBit () off] = [off,on]
  rw [raised]
  rfl

theorem coordinate_injective : Function.Injective chooseBit := by
  intro u v eq
  rcases setting_cases u with rfl | rfl <;> rcases setting_cases v with rfl | rfl
  · rfl
  · exact (different eq).elim
  · exact (different eq.symm).elim
  · rfl

/-- 每个相容着色恰在这张坐标表中出现一次。 -/
theorem coordinate_complete (c : V → Color) :
    Fiber c ↔ ∃ u ∈ switchCube [()], chooseBit u = c ∧
      ∀ v, chooseBit v = c → v = u := by
  rw [cube_one]
  constructor
  · intro hc
    rcases (fixed_iff c).mp hc with rfl | rfl
    · exact ⟨off,.head _,rfl,fun _ eq => coordinate_injective eq⟩
    · exact ⟨on,.tail _ (.head _),rfl,fun _ eq => coordinate_injective eq⟩
  · rintro ⟨u,_,rfl,_⟩
    rw [← realize_unit]
    exact (cell_iff_fiber _).mp (BitFiber.valid first_cell.1 _)

def pairEvent (u : Setting) : Prop :=
  Link E (chooseBit u) B C q s ∧ Link E (chooseBit u) B D q t

def jointEvent (u : Setting) : Prop :=
  pairEvent u ∧ Clash E (chooseBit u) p r s t

theorem pair_always (u : Setting) : pairEvent u := by
  rcases setting_cases u with rfl | rfl
  · exact reroute_both.1
  · exact reroute_both.2.1

theorem joint_iff (u : Setting) : jointEvent u ↔ u = off := by
  constructor
  · intro h
    rcases setting_cases u with rfl | rfl
    · rfl
    · exact (no_clash_second h.2).elim
  · rintro rfl
    exact ⟨pair_always _,clash_first⟩

theorem walsh_one_bit (f : Setting → Int) (k : Setting) :
    walsh [()] f k = f off + (if k () then -1 else 1) * f on := by
  unfold walsh SignCube.total
  rw [cube_one]
  cases e : k () <;> simp [SignCube.character,SignCube.sigma,e,off,on]

theorem pair_spectrum :
    walsh [()] (indicator pairEvent) off = 2 ∧
    walsh [()] (indicator pairEvent) on = 0 := by
  have a : indicator pairEvent off = 1 := by simp [indicator,pair_always]
  have b : indicator pairEvent on = 1 := by simp [indicator,pair_always]
  constructor <;> rw [walsh_one_bit,a,b] <;> rfl

theorem joint_spectrum :
    walsh [()] (indicator jointEvent) off = 1 ∧
    walsh [()] (indicator jointEvent) on = 1 := by
  have diff : on ≠ off := fun h => Bool.noConfusion (congrFun h ())
  have a : indicator jointEvent off = 1 := by simp [indicator,joint_iff]
  have b : indicator jointEvent on = 0 := by simp [indicator,joint_iff,diff]
  constructor <;> rw [walsh_one_bit,a,b] <;> rfl

theorem coverage_counts :
    Sieve.count (switchCube [()]) pairEvent = 2 ∧
    Sieve.count (switchCube [()]) jointEvent = 1 := by
  have h := SignCube.walsh_count [()] pairEvent
  have k := SignCube.walsh_count [()] jointEvent
  change walsh [()] (indicator pairEvent) off = _ at h
  change walsh [()] (indicator jointEvent) off = _ at k
  rw [pair_spectrum.1] at h
  rw [joint_spectrum.1] at k
  omega

end Xinghan.LockedFiber
