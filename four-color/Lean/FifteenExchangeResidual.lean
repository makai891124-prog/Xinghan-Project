import FifteenExchangeWeb

/-!
两边先各自验证两张空盘。再把最后四行交给系数定义，只读指定的两张盘。
-/
namespace Xinghan.Marked.Exchange

open Q Pivot Wide

variable {S : Type} [DecidableEq S]
variable {a b c d x y : S} {l k s t : List S} {ls gs : List (List S)}

theorem remaining (n : ((k++t)++s).Nodup) (c : Clean ls) (u : used ((k++t)++s) ls)
    (m : ls.length = 2*(k++t).length+2) (j : reduce k ls = some gs)
    (ia : a ∈ s) (ib : b ∈ s) (e : a ≠ b) :
    light (k++t) s ls a b = light t s gs a b := by
  have w : degreeZero ((k++t)++s) ls (mark s a b) := by
    rw [degreeZero,Twig.dots_append,Twig.dots_zero (zeroes n a b),List.length_append,m]
    have v := mark_total (List.pairwise_append.mp n).2.1 ia ib e
    omega
  have z : ∀ i ∈ k, mark s a b i = 0 := fun _ h => zeroes n _ _ _ (List.mem_append_left _ h)
  rw [List.append_assoc] at n u w
  obtain ⟨_,r,p⟩ := reduced c u j
  have g : degreeZero (t++s) gs (mark s a b) := by
    rw [degreeZero,Twig.dots_append,Twig.dots_zero z,List.length_append] at w
    rw [degreeZero]
    omega
  rw [light,light,List.append_assoc,← closed_coefficient _ n _ u _ w,prefix_value c u j z w,
      closed_coefficient _ (List.pairwise_append.mp n).2.1 _ r _ g]

end Xinghan.Marked.Exchange
