import ShiftRelay
namespace Xinghan.GapLift
open PrimeStep PeakDescent Orbit

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem relay121 : Lift 121 122 ∧ Lift 121 123 ∧
    Shift 121 29 ∧ ∀ q < 29, ¬Shift 121 q := by
  have h : Fall 121 118 := (ray_iff (by decide : 2 < 121)).mp (by unfold Ray; norm_num)
  have g : Fall 118 9 := (ray_iff (by decide : 2 < 118)).mp (by unfold Ray; norm_num)
  have k : Fall 122 9 := (ray_iff (by decide : 2 < 122)).mp (by unfold Ray; norm_num)
  have u : Fall 123 118 := (ray_iff (by decide : 2 < 123)).mp (by unfold Ray; norm_num)
  refine ⟨⟨by decide,9,.cons h (.cons g (.stop _)),k⟩,⟨by decide,118,.cons h (.stop _),u⟩,?_,?_⟩
  · unfold Shift
    norm_num
  · intro q hq
    unfold Shift
    interval_cases q <;> norm_num

end Xinghan.GapLift
