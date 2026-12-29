import FifteenListenEight

/-!
四份内边设置，每份六次亮灭，精确达到所有固定问题表的下界。此下界不用于依回答改问的决策树。
-/
namespace Xinghan.Marked.Listen

open Q Triple Triple.Mode Diamond

variable {c d b : Nat → P} {i j k r : P}
variable {x y : State}
open DASFoundations

def plan24 := short.flatMap fun c => six.map fun q => Probe.mk c q

theorem enough : scheme plan24 := by
  intro d b h
  apply (short_iff ..).mp
  intro c hc q hq
  exact h ⟨c,q⟩ (List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨q,hq,rfl⟩⟩)

theorem split_count (ts : List Probe) :
    (subset .z ts).length + (subset .a ts).length + (subset .b ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons u ts ih =>
    have a (r : P) : subset r (u::ts) =
        if focus u=r then u :: subset r ts else subset r ts := by simp [subset,List.filter_cons]
    cases e : focus u <;> simp [a,e] <;> omega

theorem minimum {ts : List Probe} (p : scheme ts) : 24 ≤ ts.length := by
  have := eight p .z
  have := eight p .a
  have := eight p .b
  have := split_count ts
  omega

theorem optimum : scheme plan24 ∧ plan24.length=24 ∧
    (∀ ts,scheme ts → plan24.length ≤ ts.length) :=
  ⟨enough,rfl,fun _ h => minimum h⟩

end Xinghan.Marked.Listen
