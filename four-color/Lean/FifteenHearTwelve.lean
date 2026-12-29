import FifteenHearDark

/-!
假如十一问够，沿全灭路径先走六步，剩余五问至多分出三十二种。某组不足两题会留四十一种，三组各两题会留下至少四十二种。
-/
namespace Xinghan.Marked.Listen.Hear

open Q DASFoundations

variable {q x y : State} {r i j k t u : P}
open Tree
variable {s : Rule}

theorem six_dark {l : List State} (h : l.length≤6) : 41≤cards (silent l) := by
  have a := dark_bound .z (keep .z l)
  have b := dark_bound .a (keep .a l)
  have c := dark_bound .b (keep .b l)
  have d := separated l
  change 41≤four .z _ + four .a _ + four .b _
  rw [isolated,isolated,isolated]
  omega

theorem at_least (h : Good s) : 12≤depth s := by
  have exactness : distinguishes (fun _ => true) s := fun x y _ _ e => h _ _ e
  apply Classical.byContradiction
  intro a
  obtain ⟨l,t,b⟩ := cut exactness 5 6 (by omega)
  simp only [Bool.true_and] at b
  change cards (silent l) ≤ (2:Int)^5 at b
  have w := six_dark t
  have q : (2:Int)^5=32 := rfl
  omega

theorem lower {p : Physical} (h : Exact p) : 12≤depth p := by
  have m := at_least (to_ideal h)
  rwa [same_depth] at m

end Xinghan.Marked.Listen.Hear
